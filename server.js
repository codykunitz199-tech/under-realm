'use strict';
// The Under Realm multiplayer server (Phase 1 of MULTIPLAYER_PLAN.md).
//
// Plain Node.js, no npm packages: it serves the game page, runs a hand-written WebSocket
// (RFC 6455) on /ws, relays players' moves, block edits, chest contents, the mobs each
// player's game runs and hits between players and mobs, and saves the
// changed blocks and chests to DATA_DIR/world.json. Terrain is never sent: every browser
// builds it from the seed. Run it with `node server.js` (see README.md).
//
// Settings (environment variables, or options passed to startServer):
//   PORT (8080), HOST (0.0.0.0), DATA_DIR (server/data), MAX_PLAYERS (20),
//   GAME_HTML (the game page to serve; default: newest dist/The_Under_Realm_*.html),
//   WORLD_SEED (only used when the world file is first created; default 0),
//   PVP (players can hit each other; default on), TEST_KIT (the @)!@ test kit works; default off).

const http = require('http');
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');
const { URL } = require('url');

const PROTOCOL = 1;
const WS_GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
const MAX_MESSAGE_BYTES = 64 * 1024;
const MAX_SEND_BACKLOG_BYTES = 16 * 1024 * 1024;
const WORLD_FILE_VERSION = 1;

// World limits (PROJECT_NOTES.md section 4: X and Z from -5000 to 5000, Y -591 to 226).
const BLOCK_MIN_XZ = -5000;
const BLOCK_MAX_XZ = 4999;
const BLOCK_MIN_Y = -591;
const BLOCK_MAX_Y = 226;
const MOVE_MIN_XZ = -5000;
const MOVE_MAX_XZ = 5000;
const MOVE_MIN_Y = -600;
const MOVE_MAX_Y = 300;
const MAX_BLOCK_TYPE = 255;
const MAX_ITEM_ID = 1000;
const MAX_STACK = 999;
const CHEST_SLOTS = 27;
const NAME_MAX = 16;

const MOVE_BROADCAST_INTERVAL_MS = 100;   // at most 10 move broadcasts a second per player
const EDITS_PER_SECOND = 40;
const CHESTS_PER_SECOND = 20;

const DEFAULTS = {
    port: 8080,
    host: '0.0.0.0',
    maxPlayers: 20,
    pingIntervalMs: 30000,
    idleTimeoutMs: 75000,
    helloTimeoutMs: 30000,
    saveIntervalMs: 5000
};

// ---------------------------------------------------------------------------------------
// Small helpers and message rules (no sockets here, so they are easy to test and reuse).
// ---------------------------------------------------------------------------------------

const isFiniteNumber = v => typeof v === 'number' && Number.isFinite(v);
const isIntIn = (v, min, max) => Number.isInteger(v) && v >= min && v <= max;
const clamp = (v, min, max) => Math.min(max, Math.max(min, v));
const roundTo = (v, places) => {
    const r = Math.round(v * places) / places;
    return r === 0 ? 0 : r;   // no -0
};
const isPlainObject = v => v !== null && typeof v === 'object' && !Array.isArray(v);
const SAFE_KEY = /^[A-Za-z][A-Za-z0-9_]{0,23}$/;

function sanitizeName(raw) {
    const text = typeof raw === 'string' ? raw.slice(0, 200) : '';
    const name = text.replace(/[^A-Za-z0-9 _]/g, '').replace(/\s+/g, ' ').trim().slice(0, NAME_MAX).trim();
    return name || 'Player';
}

// Makes a name unique among names already online (case-insensitive): Sam, Sam2, Sam3, ...
function makeUniqueName(base, takenNames) {
    const taken = new Set(Array.from(takenNames, n => n.toLowerCase()));
    if (!taken.has(base.toLowerCase())) return base;
    for (let n = 2; ; n++) {
        const suffix = String(n);
        const name = base.slice(0, NAME_MAX - suffix.length).trimEnd() + suffix;
        if (!taken.has(name.toLowerCase())) return name;
    }
}

// Reads a move (or the optional position in hello). Returns null if anything given is invalid.
function parseMoveState(msg) {
    if (!isFiniteNumber(msg.x) || !isFiniteNumber(msg.y) || !isFiniteNumber(msg.z)) return null;
    const state = {
        x: roundTo(clamp(msg.x, MOVE_MIN_XZ, MOVE_MAX_XZ), 1000),
        y: roundTo(clamp(msg.y, MOVE_MIN_Y, MOVE_MAX_Y), 1000),
        z: roundTo(clamp(msg.z, MOVE_MIN_XZ, MOVE_MAX_XZ), 1000)
    };
    for (const key of ['yaw', 'pitch']) {
        if (msg[key] === undefined) continue;
        if (!isFiniteNumber(msg[key])) return null;
        state[key] = roundTo(msg[key], 10000);
    }
    if (msg.held !== undefined) {
        if (msg.held === null) state.held = 0;
        else if (isIntIn(msg.held, 0, MAX_ITEM_ID)) state.held = msg.held;
        else return null;
    }
    if (msg.armor !== undefined) {
        if (!Array.isArray(msg.armor) || msg.armor.length > 4) return null;
        if (!msg.armor.every(a => a === null || isIntIn(a, 0, MAX_ITEM_ID))) return null;
        state.armor = msg.armor.slice();
    }
    return state;
}

function isValidBlockPos(x, y, z) {
    return isIntIn(x, BLOCK_MIN_XZ, BLOCK_MAX_XZ) && isIntIn(z, BLOCK_MIN_XZ, BLOCK_MAX_XZ) && isIntIn(y, BLOCK_MIN_Y, BLOCK_MAX_Y);
}

// A small flat object, e.g. { tier: 'divine', level: 3 }. Returns undefined if invalid.
function sanitizeSmallObject(value) {
    if (!isPlainObject(value)) return undefined;
    const keys = Object.keys(value);
    if (keys.length > 6) return undefined;
    const out = {};
    for (const key of keys) {
        if (!SAFE_KEY.test(key)) return undefined;
        const v = value[key];
        if (typeof v === 'string' && v.length <= 32) out[key] = v;
        else if (isFiniteNumber(v) || typeof v === 'boolean') out[key] = v;
        else return undefined;
    }
    return out;
}

// The game stores enchantments as an object keyed by kind ({ sharpness: { tier, level } });
// an array of up to 4 small objects is accepted too. Returns undefined if invalid.
function sanitizeEnchantments(value) {
    if (Array.isArray(value)) {
        if (value.length > 4) return undefined;
        const out = value.map(sanitizeSmallObject);
        return out.includes(undefined) ? undefined : out;
    }
    if (!isPlainObject(value)) return undefined;
    const keys = Object.keys(value);
    if (keys.length > 4) return undefined;
    const out = {};
    for (const key of keys) {
        if (!SAFE_KEY.test(key)) return undefined;
        const entry = sanitizeSmallObject(value[key]);
        if (entry === undefined) return undefined;
        out[key] = entry;
    }
    return out;
}

// One chest slot: null, or { id, count, stackType?, enchantments?, durability? }. Anything
// else is stripped; an invalid slot becomes null.
function sanitizeSlot(slot) {
    if (!isPlainObject(slot)) return null;
    if (!isIntIn(slot.id, 0, MAX_ITEM_ID) || !isIntIn(slot.count, 1, MAX_STACK)) return null;
    const out = { id: slot.id, count: slot.count };
    // Block and item IDs overlap (a stick is ID 13), so the game marks some stacks.
    if (slot.stackType === 'block' || slot.stackType === 'item') out.stackType = slot.stackType;
    if (slot.enchantments !== undefined && slot.enchantments !== null) {
        const enchantments = sanitizeEnchantments(slot.enchantments);
        if (enchantments === undefined) return null;
        out.enchantments = enchantments;
    }
    if (slot.durability !== undefined && slot.durability !== null) {
        if (!isFiniteNumber(slot.durability)) return null;
        out.durability = slot.durability;
    }
    return out;
}

function sanitizeSlots(slots) {
    if (!Array.isArray(slots) || slots.length > CHEST_SLOTS) return null;
    return slots.map(sanitizeSlot);
}

function parseBlockKey(key) {
    const m = /^(-?\d+),(-?\d+),(-?\d+)$/.exec(key);
    if (!m) return null;
    const x = Number(m[1]), y = Number(m[2]), z = Number(m[3]);
    return isValidBlockPos(x, y, z) ? [x, y, z] : null;
}

function compareVersions(a, b) {
    const pa = a.split('.').map(Number), pb = b.split('.').map(Number);
    for (let i = 0; i < Math.max(pa.length, pb.length); i++) {
        const d = (pa[i] || 0) - (pb[i] || 0);
        if (d) return d;
    }
    return 0;
}

// Newest The_Under_Realm_<version>.html in a folder (10.0.116 beats 10.0.99), or null.
function findNewestGameHtml(dir) {
    let names;
    try { names = fs.readdirSync(dir); } catch { return null; }
    let best = null;
    for (const name of names) {
        const m = /^The_Under_Realm_(\d+(?:\.\d+)*)\.html$/.exec(name);
        if (m && (!best || compareVersions(m[1], best.version) > 0)) best = { name, version: m[1] };
    }
    return best ? path.join(dir, best.name) : null;
}

// Token bucket: `rate` actions a second, bursts up to `rate`.
// ---------------------------------------------------------------------------------------
// Shared mobs and combat (10.0.117). Each player's game runs the mobs it spawned and sends
// them out ('mobs'); the server only checks messages and passes them on. A hit on someone
// else's mob goes to the game that runs it ('mobhit'); a hit on a player goes to that
// player's game ('hit'), which applies it with its own armor. PvP can be switched off.
// ---------------------------------------------------------------------------------------

const MOB_TYPES = new Set(['cow', 'zombie', 'skeleton', 'drowned_sailor', 'tide_warden']);
const MOB_STATE_PATTERN = /^[a-z_]{1,16}$/;
const ZOMBIE_ARMOR_TIERS = new Set(['iron', 'diamond', 'topaz', 'viridion']);
const SPAWN_LAYERS = new Set(['stone', 'deepslate', 'gloomstone']);
const HIT_SOURCES = new Set(['player', 'zombie', 'skeleton', 'magic']);
const MAX_MOBS_PER_MESSAGE = 48;
const MAX_HIT_DAMAGE = 50;
const MOB_MESSAGES_PER_SECOND = 8;
const HITS_PER_SECOND = 20;
const ARROWS_PER_SECOND = 6;

const isMovePos = (x, y, z) => isFiniteNumber(x) && isFiniteNumber(y) && isFiniteNumber(z) &&
    x >= MOVE_MIN_XZ && x <= MOVE_MAX_XZ && z >= MOVE_MIN_XZ && z <= MOVE_MAX_XZ && y >= MOVE_MIN_Y && y <= MOVE_MAX_Y;
const inRange = (v, min, max) => isFiniteNumber(v) && v >= min && v <= max;

// One mob as its game describes it: { i, k (type), x, y, z, r (facing), h, m (health, max),
// s (state), f (flags), sp (how it was spawned: size, name, armor...) }. Null if invalid.
function sanitizeMob(m) {
    if (!isPlainObject(m) || !isIntIn(m.i, 1, 2147483647) || !MOB_TYPES.has(m.k)) return null;
    if (!isMovePos(m.x, m.y, m.z) || !isFiniteNumber(m.r) || !inRange(m.h, 0, 10000) || !inRange(m.m, 0.1, 10000)) return null;
    const mob = {
        i: m.i, k: m.k, x: roundTo(m.x, 100), y: roundTo(m.y, 100), z: roundTo(m.z, 100), r: roundTo(m.r % (Math.PI * 2), 1000),
        h: roundTo(m.h, 100), m: roundTo(m.m, 100),
        s: typeof m.s === 'string' && MOB_STATE_PATTERN.test(m.s) ? m.s : 'idle',
        f: isIntIn(m.f, 0, 15) ? m.f : 0
    };
    if (isPlainObject(m.sp)) {
        const sp = {}, src = m.sp;
        if (inRange(src.sc, 0.2, 5)) sp.sc = src.sc;
        if (inRange(src.rd, 0.1, 3)) sp.rd = src.rd;
        if (inRange(src.ht, 0.2, 6)) sp.ht = src.ht;
        if (inRange(src.ad, 0, MAX_HIT_DAMAGE)) sp.ad = src.ad;
        if (src.b === true) sp.b = true;
        if (typeof src.n === 'string') { const n = src.n.replace(/[^A-Za-z0-9 '\-]/g, '').slice(0, 32); if (n) sp.n = n; }
        if (isIntIn(src.tn, 0, 0xffffff)) sp.tn = src.tn;
        if (SPAWN_LAYERS.has(src.sl)) sp.sl = src.sl;
        if (isPlainObject(src.ap)) {
            const ap = {};
            for (const slot of ['helmet', 'chestplate', 'leggings', 'boots']) ap[slot] = ZOMBIE_ARMOR_TIERS.has(src.ap[slot]) ? src.ap[slot] : null;
            sp.ap = ap;
        }
        mob.sp = sp;
    }
    return mob;
}

// A 'mobs' message: { list: [mob...], gone: [i...], dead: [[i, killerPlayerId]...] }.
function sanitizeMobsMessage(msg) {
    if (!isPlainObject(msg)) return null;
    const list = Array.isArray(msg.list) ? msg.list.slice(0, MAX_MOBS_PER_MESSAGE).map(sanitizeMob).filter(Boolean) : [];
    const gone = Array.isArray(msg.gone) ? msg.gone.slice(0, 64).filter(i => isIntIn(i, 1, 2147483647)) : [];
    const dead = Array.isArray(msg.dead) ? msg.dead.slice(0, 16).filter(d => Array.isArray(d) && isIntIn(d[0], 1, 2147483647) && isIntIn(d[1], 0, 2147483647)).map(d => [d[0], d[1]]) : [];
    if (!list.length && !gone.length && !dead.length) return null;
    return { list, gone, dead };
}

// A hit on a player: { to, d (damage before their armor), src, x, z (where it came from), mg (magic) }.
function sanitizeHit(msg) {
    if (!isPlainObject(msg) || !isIntIn(msg.to, 1, 2147483647) || !inRange(msg.d, 0, MAX_HIT_DAMAGE) || !HIT_SOURCES.has(msg.src)) return null;
    if (!isFiniteNumber(msg.x) || !isFiniteNumber(msg.z)) return null;
    return { to: msg.to, d: roundTo(msg.d, 100), src: msg.src, x: roundTo(msg.x, 100), z: roundTo(msg.z, 100), mg: msg.mg === true };
}

// A hit on another player's mob: { to (who runs it), i (its number), d, x, z, mg, kb (knockback) }.
function sanitizeMobHit(msg) {
    if (!isPlainObject(msg) || !isIntIn(msg.to, 1, 2147483647) || !isIntIn(msg.i, 1, 2147483647) || !inRange(msg.d, 0, MAX_HIT_DAMAGE)) return null;
    if (!isFiniteNumber(msg.x) || !isFiniteNumber(msg.z)) return null;
    return { to: msg.to, i: msg.i, d: roundTo(msg.d, 100), x: roundTo(msg.x, 100), z: roundTo(msg.z, 100), mg: msg.mg === true, kb: inRange(msg.kb, 0, 10) ? msg.kb : 3.25 };
}

// An arrow a skeleton shot, so everyone sees it fly: { x, y, z, vx, vy, vz }.
function sanitizeArrow(msg) {
    if (!isPlainObject(msg) || !isMovePos(msg.x, msg.y, msg.z)) return null;
    if (![msg.vx, msg.vy, msg.vz].every(v => inRange(v, -60, 60))) return null;
    const r = v => roundTo(v, 100);
    return { x: r(msg.x), y: r(msg.y), z: r(msg.z), vx: r(msg.vx), vy: r(msg.vy), vz: r(msg.vz) };
}

// "on", "1", "true", "yes" -> true; "off", "0", "false", "no" -> false; else the fallback.
function parseSwitch(value, fallback) {
    if (value === true || value === false) return value;
    const text = String(value === undefined || value === null ? '' : value).trim().toLowerCase();
    if (['on', '1', 'true', 'yes'].includes(text)) return true;
    if (['off', '0', 'false', 'no'].includes(text)) return false;
    return fallback;
}

function createBucket(rate) {
    return { rate, tokens: rate, last: Date.now() };
}
function takeToken(bucket) {
    const now = Date.now();
    bucket.tokens = Math.min(bucket.rate, bucket.tokens + (now - bucket.last) * bucket.rate / 1000);
    bucket.last = now;
    if (bucket.tokens < 1) return false;
    bucket.tokens -= 1;
    return true;
}

// ---------------------------------------------------------------------------------------
// World file: { version: 1, seed, edits: { "x,y,z": type }, chests: { "x,y,z": slots } }
// ---------------------------------------------------------------------------------------

function loadOrCreateWorld(dataDir, seedSetting, log) {
    fs.mkdirSync(dataDir, { recursive: true });
    const file = path.join(dataDir, 'world.json');
    const world = { file, seed: 0, edits: new Map(), chests: new Map() };
    if (!fs.existsSync(file)) {
        let seed = 0;
        if (seedSetting !== undefined && seedSetting !== null && seedSetting !== '') {
            seed = Number(seedSetting);
            if (!Number.isFinite(seed)) {
                log(`WORLD_SEED "${seedSetting}" is not a number; using seed 0.`);
                seed = 0;
            }
        }
        world.seed = seed;
        writeWorldFile(world);
        log(`Created a new world file at ${file} (seed ${seed}).`);
        return world;
    }
    let data;
    try {
        data = JSON.parse(fs.readFileSync(file, 'utf8'));
    } catch (err) {
        throw new Error(`Could not read the world file ${file} (${err.message}). ` +
            'The server never replaces a damaged world: fix the file, or move it away to start a new world.');
    }
    if (!isPlainObject(data) || data.version !== WORLD_FILE_VERSION || !isFiniteNumber(data.seed)) {
        throw new Error(`The world file ${file} is not a version ${WORLD_FILE_VERSION} world. ` +
            'The server never replaces it: fix the file, or move it away to start a new world.');
    }
    world.seed = data.seed;
    let skipped = 0;
    for (const [key, type] of Object.entries(isPlainObject(data.edits) ? data.edits : {})) {
        const pos = parseBlockKey(key);
        if (pos && isIntIn(type, 0, MAX_BLOCK_TYPE)) world.edits.set(pos.join(','), [pos[0], pos[1], pos[2], type]);
        else skipped++;
    }
    for (const [key, slots] of Object.entries(isPlainObject(data.chests) ? data.chests : {})) {
        const pos = parseBlockKey(key);
        const clean = pos && sanitizeSlots(slots);
        if (clean) world.chests.set(pos.join(','), clean);
        else skipped++;
    }
    if (skipped) log(`Skipped ${skipped} invalid entries in ${file}.`);
    if (seedSetting !== undefined && seedSetting !== null && seedSetting !== '' && Number(seedSetting) !== world.seed) {
        log(`Note: WORLD_SEED is ignored because the world already exists (its seed is ${world.seed}).`);
    }
    return world;
}

function writeWorldFile(world) {
    const data = { version: WORLD_FILE_VERSION, seed: world.seed, edits: {}, chests: {} };
    for (const [key, edit] of world.edits) data.edits[key] = edit[3];
    for (const [key, slots] of world.chests) data.chests[key] = slots;
    const tmp = world.file + '.tmp';
    const fd = fs.openSync(tmp, 'w');
    try {
        fs.writeSync(fd, JSON.stringify(data));
        fs.fsyncSync(fd);
    } finally {
        fs.closeSync(fd);
    }
    try {
        fs.renameSync(tmp, world.file);
    } catch (err) {
        // Windows can refuse to replace a file another program has open; copy instead.
        if (err.code !== 'EPERM' && err.code !== 'EACCES' && err.code !== 'EBUSY') throw err;
        fs.copyFileSync(tmp, world.file);
        fs.unlinkSync(tmp);
    }
}

// ---------------------------------------------------------------------------------------
// WebSocket connection (RFC 6455, server side, text messages only).
// ---------------------------------------------------------------------------------------

const textDecoder = new TextDecoder('utf-8', { fatal: true });
const EMPTY = Buffer.alloc(0);

function isValidCloseCode(code) {
    return (code >= 1000 && code <= 1014 && code !== 1004 && code !== 1005 && code !== 1006) ||
        (code >= 3000 && code <= 4999);
}

class WsConnection {
    constructor(socket, handlers) {
        this.socket = socket;
        this.onText = handlers.onText;
        this.onClose = handlers.onClose;
        this.buffer = EMPTY;
        this.fragmentOpcode = 0;     // 0 = not inside a fragmented message
        this.fragments = [];
        this.fragmentLength = 0;
        this.state = 'open';         // open -> closing (we sent close) -> closed
        this.lastSeen = Date.now();
        this.closeTimer = null;
        this.closedFired = false;
        socket.setNoDelay(true);
        socket.setTimeout(0);
        socket.on('data', chunk => this._onData(chunk));
        socket.on('end', () => { if (!socket.destroyed) socket.end(); });
        socket.on('error', () => { /* 'close' follows */ });
        socket.on('close', () => this._onSocketClose());
    }

    send(text) {
        if (this.state !== 'open') return false;
        if (this.socket.writableLength > MAX_SEND_BACKLOG_BYTES) {
            this.destroy();          // far behind: a stuck connection, not worth the memory
            return false;
        }
        this._writeFrame(0x1, Buffer.from(text, 'utf8'));
        return true;
    }

    ping() {
        if (this.state === 'open') this._writeFrame(0x9, EMPTY);
    }

    // Starts a polite close: send a close frame and wait (briefly) for the client's reply.
    close(code = 1000, reason = '') {
        if (this.state !== 'open') return;
        this.state = 'closing';
        this._writeFrame(0x8, closePayload(code, reason));
        this._armCloseTimer(2000);
    }

    destroy() {
        this.state = 'closed';
        this.socket.destroy();
    }

    // Protocol error: send a close frame and hang up without waiting.
    _fail(code, reason) {
        if (this.state === 'open') this._writeFrame(0x8, closePayload(code, reason));
        this.state = 'closed';
        this.buffer = EMPTY;
        this.socket.end();
        this._armCloseTimer(1000);
        return null;
    }

    _armCloseTimer(ms) {
        if (this.closeTimer) return;
        this.closeTimer = setTimeout(() => this.socket.destroy(), ms);
    }

    _writeFrame(opcode, payload) {
        if (this.socket.destroyed || !this.socket.writable) return;
        const len = payload.length;
        let header;
        if (len < 126) {
            header = Buffer.alloc(2);
            header[1] = len;
        } else if (len < 65536) {
            header = Buffer.alloc(4);
            header[1] = 126;
            header.writeUInt16BE(len, 2);
        } else {
            header = Buffer.alloc(10);
            header[1] = 127;
            header.writeBigUInt64BE(BigInt(len), 2);
        }
        header[0] = 0x80 | opcode;   // FIN + opcode; server frames are never masked
        this.socket.write(len ? Buffer.concat([header, payload]) : header);
    }

    _onData(chunk) {
        if (this.state === 'closed') return;
        this.lastSeen = Date.now();
        this.buffer = this.buffer.length ? Buffer.concat([this.buffer, chunk]) : chunk;
        while (this.state !== 'closed') {
            const frame = this._readFrame();
            if (!frame) break;
            this._handleFrame(frame);
        }
    }

    // Returns the next whole frame from the buffer, or null if more bytes are needed
    // (or the connection was failed).
    _readFrame() {
        const buf = this.buffer;
        if (buf.length < 2) return null;
        const fin = (buf[0] & 0x80) !== 0;
        const rsv = buf[0] & 0x70;
        const opcode = buf[0] & 0x0f;
        const masked = (buf[1] & 0x80) !== 0;
        let len = buf[1] & 0x7f;
        let offset = 2;
        if (rsv) return this._fail(1002, 'Unexpected reserved bits');
        if (!masked) return this._fail(1002, 'Client frames must be masked');
        if ((opcode > 0x2 && opcode < 0x8) || opcode > 0xA) return this._fail(1002, 'Unknown opcode');
        const isControl = opcode >= 0x8;
        if (isControl && (!fin || len > 125)) return this._fail(1002, 'Bad control frame');
        if (len === 126) {
            if (buf.length < 4) return null;
            len = buf.readUInt16BE(2);
            offset = 4;
        } else if (len === 127) {
            if (buf.length < 10) return null;
            const big = buf.readBigUInt64BE(2);
            if (big > BigInt(MAX_MESSAGE_BYTES)) return this._fail(1009, 'Message too big');
            len = Number(big);
            offset = 10;
        }
        if (!isControl && (opcode === 0x0 ? this.fragmentLength : 0) + len > MAX_MESSAGE_BYTES) {
            return this._fail(1009, 'Message too big');
        }
        if (buf.length < offset + 4 + len) return null;
        const mask = buf.subarray(offset, offset + 4);
        const payload = Buffer.from(buf.subarray(offset + 4, offset + 4 + len));
        for (let i = 0; i < payload.length; i++) payload[i] ^= mask[i & 3];
        this.buffer = buf.subarray(offset + 4 + len);
        return { fin, opcode, payload };
    }

    _handleFrame({ fin, opcode, payload }) {
        switch (opcode) {
            case 0x0: {   // continuation
                if (!this.fragmentOpcode) return this._fail(1002, 'Unexpected continuation frame');
                this.fragmentLength += payload.length;
                if (this.fragmentOpcode === 0x1) this.fragments.push(payload);
                if (fin) {
                    const wasText = this.fragmentOpcode === 0x1;
                    const data = wasText ? Buffer.concat(this.fragments) : null;
                    this.fragmentOpcode = 0;
                    this.fragments = [];
                    this.fragmentLength = 0;
                    if (wasText) this._deliverText(data);
                }
                return;
            }
            case 0x1:
            case 0x2: {   // text / binary (binary is ignored)
                if (this.fragmentOpcode) return this._fail(1002, 'Expected a continuation frame');
                if (!fin) {
                    this.fragmentOpcode = opcode;
                    this.fragments = opcode === 0x1 ? [payload] : [];
                    this.fragmentLength = payload.length;
                } else if (opcode === 0x1) {
                    this._deliverText(payload);
                }
                return;
            }
            case 0x8:
                return this._handleClose(payload);
            case 0x9:     // ping -> pong with the same payload
                if (this.state === 'open') this._writeFrame(0xA, payload);
                return;
            case 0xA:     // pong: lastSeen was already updated
                return;
        }
    }

    _handleClose(payload) {
        if (payload.length === 1) return this._fail(1002, 'Bad close frame');
        if (payload.length >= 2 && !isValidCloseCode(payload.readUInt16BE(0))) return this._fail(1002, 'Bad close code');
        if (this.state === 'open') this._writeFrame(0x8, payload.length >= 2 ? payload.subarray(0, 2) : EMPTY);
        this.state = 'closed';
        this.buffer = EMPTY;
        this.socket.end();
        this._armCloseTimer(1000);
    }

    _deliverText(data) {
        if (this.state !== 'open') return;
        let text;
        try {
            text = textDecoder.decode(data);
        } catch {
            return this._fail(1007, 'Text must be UTF-8');
        }
        try {
            this.onText(text);
        } catch (err) {
            // A bad message must never take the server down.
        }
    }

    _onSocketClose() {
        this.state = 'closed';
        if (this.closeTimer) clearTimeout(this.closeTimer);
        this.closeTimer = null;
        if (this.closedFired) return;
        this.closedFired = true;
        try { this.onClose(); } catch { /* ignore */ }
    }
}

function closePayload(code, reason) {
    const reasonBytes = Buffer.from(String(reason || ''), 'utf8').subarray(0, 120);
    const out = Buffer.alloc(2 + reasonBytes.length);
    out.writeUInt16BE(code, 0);
    reasonBytes.copy(out, 2);
    return out;
}

function rejectUpgrade(socket, status, text, extraHeaders = '') {
    const body = text + '\n';
    socket.on('error', () => {});
    socket.end(`HTTP/1.1 ${status}\r\nConnection: close\r\nContent-Type: text/plain; charset=utf-8\r\n` +
        `Content-Length: ${Buffer.byteLength(body)}\r\n${extraHeaders}\r\n${body}`);
    setTimeout(() => socket.destroy(), 1000).unref();
}

// ---------------------------------------------------------------------------------------
// The game server.
// ---------------------------------------------------------------------------------------

function resolveConfig(options) {
    const env = process.env;
    const pick = (opt, envValue, fallback) => (opt !== undefined ? opt : (envValue !== undefined && envValue !== '' ? envValue : fallback));
    const config = {
        port: Number(pick(options.port, env.PORT, DEFAULTS.port)),
        host: String(pick(options.host, env.HOST, DEFAULTS.host)),
        dataDir: options.dataDir !== undefined ? path.resolve(options.dataDir)
            : (env.DATA_DIR ? path.resolve(env.DATA_DIR) : path.join(__dirname, 'data')),
        maxPlayers: Math.max(1, Math.floor(Number(pick(options.maxPlayers, env.MAX_PLAYERS, DEFAULTS.maxPlayers))) || DEFAULTS.maxPlayers),
        gameHtml: pick(options.gameHtml, env.GAME_HTML, null),
        distDir: options.distDir !== undefined ? path.resolve(options.distDir) : path.join(__dirname, '..', 'dist'),
        seed: pick(options.seed, env.WORLD_SEED, undefined),
        pingIntervalMs: options.pingIntervalMs || DEFAULTS.pingIntervalMs,
        idleTimeoutMs: options.idleTimeoutMs || DEFAULTS.idleTimeoutMs,
        helloTimeoutMs: options.helloTimeoutMs || DEFAULTS.helloTimeoutMs,
        saveIntervalMs: options.saveIntervalMs || DEFAULTS.saveIntervalMs,
        pvp: parseSwitch(pick(options.pvp, env.PVP, true), true),               // players can hit each other
        testKit: parseSwitch(pick(options.testKit, env.TEST_KIT, false), false), // the @)!@ test kit works here
        log: typeof options.log === 'function' ? options.log : () => {}
    };
    if (!Number.isInteger(config.port) || config.port < 0 || config.port > 65535) throw new Error(`Bad PORT: ${config.port}`);
    return config;
}

// GAME_HTML may be absolute, relative to where the server was started, or relative to
// this folder (handy on hosts that start in server/).
function resolveGameHtml(config) {
    if (config.gameHtml) {
        const p = String(config.gameHtml);
        const candidates = path.isAbsolute(p) ? [p] : [path.resolve(process.cwd(), p), path.resolve(__dirname, p)];
        return candidates.find(c => fs.existsSync(c) && fs.statSync(c).isFile()) || null;
    }
    return findNewestGameHtml(config.distDir);
}

// A built game names its version in <meta name="under-realm-version">. When the server hands
// out the page it adds <meta name="under-realm-server"> next to it, so the game knows it came
// from a game server and joins this one by default (26_multiplayer.js).
const GAME_VERSION_META = /<meta name="under-realm-version" content="(\d+\.\d+\.\d+)">/;
const VERSION_PATTERN = /^\d+\.\d+\.\d+$/;
function prepareGamePage(text) {
    const m = String(text).match(GAME_VERSION_META);
    if (!m) return { version: null, text: String(text) };
    return { version: m[1], text: text.replace(m[0], '<meta name="under-realm-server" content="this">' + m[0]) };
}

function startServer(options = {}) {
    let config;
    let world;
    try {
        config = resolveConfig(options);
        world = loadOrCreateWorld(config.dataDir, config.seed, config.log);
    } catch (err) {
        return Promise.reject(err);
    }
    const log = config.log;
    const clients = new Set();          // every WebSocket connection
    const players = new Map();          // id -> player (connections that said hello)
    let nextPlayerId = 1;
    let dirty = false;
    let saveTimer = null;
    let shuttingDown = false;
    let gamePage = null;                // the prepared game page, read again when the file changes

    function readGamePage() {
        const file = resolveGameHtml(config);
        if (!file) return null;
        const stat = fs.statSync(file);
        if (!gamePage || gamePage.file !== file || gamePage.mtimeMs !== stat.mtimeMs || gamePage.size !== stat.size) {
            const page = prepareGamePage(fs.readFileSync(file, 'utf8'));
            gamePage = { file, mtimeMs: stat.mtimeMs, size: stat.size, version: page.version, body: Buffer.from(page.text, 'utf8') };
        }
        return gamePage;
    }
    function currentGameVersion() {
        try { const page = readGamePage(); return page ? page.version : null; } catch { return null; }
    }

    function saveNow() {
        if (!dirty) return true;
        try {
            writeWorldFile(world);
            dirty = false;
            return true;
        } catch (err) {
            log(`Could not save the world: ${err.message}`);
            return false;
        }
    }
    function markDirty() {
        dirty = true;
        if (saveTimer || shuttingDown) return;
        saveTimer = setTimeout(() => {
            saveTimer = null;
            if (!saveNow()) markDirty();   // try again later
        }, config.saveIntervalMs);
    }

    function publicState(p) {
        return { id: p.id, name: p.name, x: p.x, y: p.y, z: p.z, yaw: p.yaw, pitch: p.pitch, held: p.held, armor: p.armor };
    }
    function sendTo(client, obj) {
        client.conn.send(JSON.stringify(obj));
    }
    function broadcast(obj, except) {
        const text = JSON.stringify(obj);
        for (const p of players.values()) if (p !== except) p.client.conn.send(text);
    }

    function handleHello(client, msg) {
        if (msg.protocol !== PROTOCOL) {
            sendTo(client, {
                t: 'error', code: 'protocol',
                message: `This server runs a different version of the game (protocol ${PROTOCOL}). Please update your game and try again.`
            });
            client.conn.close(1008, 'Wrong game version');
            return;
        }
        // Everyone plays the same version as the page this server hands out (when it has one).
        // A game that doesn't say its version (older tools) is let in.
        const serverVersion = currentGameVersion();
        const clientVersion = typeof msg.version === 'string' && VERSION_PATTERN.test(msg.version) ? msg.version : null;
        if (serverVersion && clientVersion && clientVersion !== serverVersion) {
            sendTo(client, {
                t: 'error', code: 'version', version: serverVersion,
                message: `This server runs version ${serverVersion} of the game, and yours is ${clientVersion}. Open the game from this server's own page to get the same version.`
            });
            client.conn.close(1008, 'Different game version');
            return;
        }
        if (players.size >= config.maxPlayers) {
            sendTo(client, { t: 'error', code: 'full', message: 'Server is full' });
            client.conn.close(1013, 'Server is full');
            return;
        }
        const name = makeUniqueName(sanitizeName(msg.name), Array.from(players.values(), p => p.name));
        const player = {
            id: nextPlayerId++, name, client,
            x: 0, y: 0, z: 0, yaw: 0, pitch: 0, held: 0, armor: [null, null, null, null],
            lastMoveSent: 0, moveTimer: null,
            edits: createBucket(EDITS_PER_SECOND),
            chestUpdates: createBucket(CHESTS_PER_SECOND),
            mobMessages: createBucket(MOB_MESSAGES_PER_SECOND),
            hits: createBucket(HITS_PER_SECOND),
            arrows: createBucket(ARROWS_PER_SECOND)
        };
        const start = parseMoveState(msg);   // optional starting position in hello
        if (start) Object.assign(player, start);
        const others = Array.from(players.values(), publicState);
        client.player = player;
        players.set(player.id, player);
        if (client.helloTimer) clearTimeout(client.helloTimer);
        client.helloTimer = null;
        sendTo(client, {
            t: 'welcome', protocol: PROTOCOL, id: player.id, name: player.name, seed: world.seed,
            edits: Array.from(world.edits.values()),
            chests: Object.fromEntries(world.chests),
            players: others,
            pvp: config.pvp, testKit: config.testKit
        });
        broadcast({ t: 'join', ...publicState(player) }, player);
        log(`${player.name} joined (${players.size} online).`);
    }

    function sendMove(player) {
        player.lastMoveSent = Date.now();
        const { name, ...state } = publicState(player);
        broadcast({ t: 'move', ...state }, player);
    }

    function handleMove(player, msg) {
        const state = parseMoveState(msg);
        if (!state) return;
        Object.assign(player, state);
        const wait = MOVE_BROADCAST_INTERVAL_MS - (Date.now() - player.lastMoveSent);
        if (wait <= 0) {
            sendMove(player);
        } else if (!player.moveTimer) {
            // Too soon: keep the newest state and send it when the 100 ms window ends.
            player.moveTimer = setTimeout(() => {
                player.moveTimer = null;
                try {
                    if (players.get(player.id) === player) sendMove(player);
                } catch (err) {
                    log(`Move error: ${err.message}`);
                }
            }, wait);
        }
    }

    function handleEdit(player, msg) {
        const { x, y, z, type } = msg;
        if (!isValidBlockPos(x, y, z) || !isIntIn(type, 0, MAX_BLOCK_TYPE)) return;
        if (!takeToken(player.edits)) return;
        world.edits.set(`${x},${y},${z}`, [x, y, z, type]);
        markDirty();
        broadcast({ t: 'edit', id: player.id, x, y, z, type }, player);
    }

    function handleChest(player, msg) {
        const { x, y, z } = msg;
        if (!isValidBlockPos(x, y, z)) return;
        const slots = sanitizeSlots(msg.slots);
        if (!slots) return;
        if (!takeToken(player.chestUpdates)) return;
        world.chests.set(`${x},${y},${z}`, slots);
        markDirty();
        broadcast({ t: 'chest', id: player.id, x, y, z, slots }, player);
    }

    function sendToPlayer(id, obj) {
        const target = players.get(id);
        if (target) sendTo(target.client, obj);
    }
    function handleMobs(player, msg) {
        if (!takeToken(player.mobMessages)) return;
        const clean = sanitizeMobsMessage(msg);
        if (clean) broadcast({ t: 'mobs', o: player.id, ...clean }, player);
    }
    function handleMobHit(player, msg) {
        const hit = sanitizeMobHit(msg);
        if (!hit || hit.to === player.id || !takeToken(player.hits)) return;
        sendToPlayer(hit.to, { t: 'mobhit', from: player.id, i: hit.i, d: hit.d, x: hit.x, z: hit.z, mg: hit.mg, kb: hit.kb });
    }
    function handleHit(player, msg) {
        const hit = sanitizeHit(msg);
        if (!hit || hit.to === player.id) return;
        if (hit.src === 'player' && !config.pvp) return;
        if (!takeToken(player.hits)) return;
        sendToPlayer(hit.to, { t: 'hit', from: player.id, d: hit.d, src: hit.src, x: hit.x, z: hit.z, mg: hit.mg });
    }
    function handleArrow(player, msg) {
        const arrow = sanitizeArrow(msg);
        if (arrow && takeToken(player.arrows)) broadcast({ t: 'arrow', from: player.id, ...arrow }, player);
    }

    function handleText(client, text) {
        if (shuttingDown) return;
        let msg;
        try { msg = JSON.parse(text); } catch { return; }
        if (!isPlainObject(msg) || typeof msg.t !== 'string') return;
        const player = client.player;
        if (!player) {
            if (msg.t === 'hello') handleHello(client, msg);
            return;
        }
        switch (msg.t) {
            case 'move': return handleMove(player, msg);
            case 'edit': return handleEdit(player, msg);
            case 'chest': return handleChest(player, msg);
            case 'mobs': return handleMobs(player, msg);
            case 'mobhit': return handleMobHit(player, msg);
            case 'hit': return handleHit(player, msg);
            case 'arrow': return handleArrow(player, msg);
            default: return;   // unknown types (and a second hello) are ignored; no chat yet
        }
    }

    function handleClientClosed(client) {
        clients.delete(client);
        if (client.helloTimer) clearTimeout(client.helloTimer);
        const player = client.player;
        if (!player || players.get(player.id) !== player) return;
        players.delete(player.id);
        if (player.moveTimer) clearTimeout(player.moveTimer);
        if (!shuttingDown) {
            broadcast({ t: 'leave', id: player.id });
            log(`${player.name} left (${players.size} online).`);
        }
    }

    function handleUpgrade(req, socket, head) {
        try {
            let pathname = '';
            try { pathname = new URL(req.url, 'http://localhost').pathname; } catch { /* bad URL */ }
            if (pathname !== '/ws' || req.method !== 'GET' || shuttingDown) return rejectUpgrade(socket, '400 Bad Request', 'Bad Request');
            const upgrade = String(req.headers.upgrade || '').toLowerCase();
            const connection = String(req.headers.connection || '').toLowerCase().split(',').map(s => s.trim());
            const key = String(req.headers['sec-websocket-key'] || '').trim();
            if (upgrade !== 'websocket' || !connection.includes('upgrade') || Buffer.from(key, 'base64').length !== 16) {
                return rejectUpgrade(socket, '400 Bad Request', 'Bad Request');
            }
            if (String(req.headers['sec-websocket-version'] || '').trim() !== '13') {
                return rejectUpgrade(socket, '426 Upgrade Required', 'WebSocket version 13 only', 'Sec-WebSocket-Version: 13\r\n');
            }
            if (clients.size >= config.maxPlayers + 10) return rejectUpgrade(socket, '503 Service Unavailable', 'Server is busy');
            const accept = crypto.createHash('sha1').update(key + WS_GUID).digest('base64');
            socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n' +
                `Sec-WebSocket-Accept: ${accept}\r\n\r\n`);
            const client = { conn: null, player: null, helloTimer: null };
            client.conn = new WsConnection(socket, {
                onText: text => handleText(client, text),
                onClose: () => handleClientClosed(client)
            });
            clients.add(client);
            client.helloTimer = setTimeout(() => {
                client.helloTimer = null;
                if (!client.player) client.conn.close(1008, 'No hello');
            }, config.helloTimeoutMs);
            if (head && head.length) client.conn._onData(head);
        } catch (err) {
            log(`Upgrade error: ${err.message}`);
            socket.destroy();
        }
    }

    function handleRequest(req, res) {
        try {
            let pathname = '';
            try { pathname = new URL(req.url, 'http://localhost').pathname; } catch { /* bad URL */ }
            const isGet = req.method === 'GET' || req.method === 'HEAD';
            const sendText = (status, text) => {
                res.writeHead(status, { 'Content-Type': 'text/plain; charset=utf-8', 'Content-Length': Buffer.byteLength(text) });
                res.end(req.method === 'HEAD' ? undefined : text);
            };
            if (isGet && pathname === '/health') return sendText(200, 'ok');
            if (isGet && pathname === '/') {
                const page = readGamePage();
                if (!page) return sendText(404, 'No game file found. Build the game (tools/build.ps1) or set GAME_HTML.\n');
                res.writeHead(200, {
                    'Content-Type': 'text/html; charset=utf-8',
                    'Content-Length': page.body.length,
                    'Cache-Control': 'no-cache'
                });
                return res.end(req.method === 'HEAD' ? undefined : page.body);
            }
            return sendText(404, 'Not found\n');
        } catch (err) {
            log(`Request error: ${err.message}`);
            try {
                if (!res.headersSent) res.writeHead(500, { 'Content-Type': 'text/plain; charset=utf-8' });
                res.end('Server error\n');
            } catch { res.destroy(); }
        }
    }

    const server = http.createServer(handleRequest);
    server.on('upgrade', handleUpgrade);
    server.on('clientError', (err, socket) => {
        if (socket.writable) socket.end('HTTP/1.1 400 Bad Request\r\nConnection: close\r\n\r\n');
        else socket.destroy();
    });

    const keepAliveTimer = setInterval(() => {
        const now = Date.now();
        for (const client of clients) {
            try {
                if (now - client.conn.lastSeen > config.idleTimeoutMs) client.conn.destroy();
                else client.conn.ping();
            } catch (err) {
                log(`Keepalive error: ${err.message}`);
            }
        }
    }, config.pingIntervalMs);

    let closePromise = null;
    function close() {
        if (closePromise) return closePromise;
        shuttingDown = true;
        clearInterval(keepAliveTimer);
        if (saveTimer) clearTimeout(saveTimer);
        saveTimer = null;
        saveNow();
        closePromise = new Promise(resolve => {
            const force = setTimeout(() => {
                for (const client of clients) client.conn.destroy();
                if (typeof server.closeAllConnections === 'function') server.closeAllConnections();
            }, 1500);
            server.close(() => {
                clearTimeout(force);
                resolve();
            });
            if (typeof server.closeIdleConnections === 'function') server.closeIdleConnections();
            for (const client of clients) {
                client.conn.close(1001, 'Server shutting down');
                client.conn.socket.end();
            }
        });
        return closePromise;
    }

    return new Promise((resolve, reject) => {
        server.once('error', err => {
            clearInterval(keepAliveTimer);
            reject(err);
        });
        server.listen(config.port, config.host, () => {
            const address = server.address();
            resolve({
                port: address.port,
                host: config.host,
                dataDir: config.dataDir,
                pvp: config.pvp,
                testKit: config.testKit,
                close,
                save: () => { dirty = true; return saveNow(); },
                stats: () => ({ players: players.size, connections: clients.size, edits: world.edits.size, chests: world.chests.size })
            });
        });
    });
}

module.exports = {
    startServer,
    PROTOCOL,
    sanitizeName,
    makeUniqueName,
    parseMoveState,
    sanitizeSlots,
    sanitizeMob,
    sanitizeMobsMessage,
    sanitizeHit,
    sanitizeMobHit,
    sanitizeArrow,
    parseSwitch,
    findNewestGameHtml,
    prepareGamePage,
    compareVersions
};

if (require.main === module) {
    const log = (...args) => console.log(new Date().toISOString(), ...args);
    startServer({ log }).then(handle => {
        const shown = handle.host === '0.0.0.0' ? 'localhost' : handle.host;
        const s = handle.stats();
        log(`The Under Realm server is running: http://${shown}:${handle.port} (game) and ws://${shown}:${handle.port}/ws`);
        log(`World data: ${handle.dataDir} (${s.edits} changed blocks, ${s.chests} chests). Press Ctrl+C to stop.`);
        log(`PvP is ${handle.pvp ? 'on' : 'off'} (PVP). The @)!@ test kit is ${handle.testKit ? 'on' : 'off'} (TEST_KIT).`);
        let stopping = false;
        const stop = signal => {
            if (stopping) return;
            stopping = true;
            log(`${signal}: saving the world and stopping...`);
            handle.close().then(() => process.exit(0), () => process.exit(1));
        };
        process.on('SIGINT', () => stop('SIGINT'));
        process.on('SIGTERM', () => stop('SIGTERM'));
        process.on('uncaughtException', err => {
            log('Unexpected error:', err && err.stack || err);
            try { handle.save(); } catch { /* ignore */ }
            process.exit(1);
        });
    }, err => {
        console.error(`Could not start the server: ${err.message}`);
        process.exit(1);
    });
}
