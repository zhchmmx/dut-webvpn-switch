// ==UserScript==
// @name         大工 WebVPN 切换
// @namespace    https://github.com/zhchmmx/my-dut
// @version      0.1.0
// @description  在脚本管理器菜单里点一下，把当前网页切换成学校 WebVPN 地址或切回直连地址。不自动改写任何链接。
// @match        *://*/*
// @run-at       document-start
// @connect      webvpn.dlut.edu.cn
// @grant        GM_registerMenuCommand
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_deleteValue
// @grant        GM_xmlhttpRequest
// ==/UserScript==

// 网瑞达 wengine 网关参数。key 和 iv 是同一个固定值，所以 wrap 可以反向解回来。
const VPN = 'https://webvpn.dlut.edu.cn';
const VPN_LOGIN = VPN + '/login?cas_login=true';
const KEY = 'Wxzxvpn2023key@$';
const PENDING_KEY = 'pending';
const PENDING_TTL = 10 * 60 * 1000;

// ---------- AES-128 块加密 + CFB（key = iv，NoPadding） ----------

const gmul = (a, b) => {
  let r = 0;
  while (b) {
    if (b & 1) r ^= a;
    a = ((a << 1) ^ (a & 0x80 ? 0x1b : 0)) & 0xff;
    b >>= 1;
  }
  return r;
};

const SBOX = (() => {
  const inv = new Uint8Array(256);
  for (let a = 1; a < 256; a++) {
    for (let b = 1; b < 256; b++) {
      if (gmul(a, b) === 1) { inv[a] = b; break; }
    }
  }
  const s = new Uint8Array(256);
  for (let i = 0; i < 256; i++) {
    const x = inv[i];
    let y = x;
    for (let k = 0; k < 4; k++) y ^= ((x << (k + 1)) | (x >> (7 - k))) & 0xff;
    s[i] = (y ^ 0x63) & 0xff;
  }
  return s;
})();

const KEY_BYTES = new TextEncoder().encode(KEY); // 16 字节 → AES-128

const ROUND_KEYS = (() => {
  const w = new Uint8Array(176);
  w.set(KEY_BYTES);
  let rcon = 1;
  for (let i = 16; i < 176; i += 4) {
    let t0 = w[i - 4], t1 = w[i - 3], t2 = w[i - 2], t3 = w[i - 1];
    if ((i / 4) % 4 === 0) {
      const tmp = t0;
      t0 = SBOX[t1] ^ rcon; t1 = SBOX[t2]; t2 = SBOX[t3]; t3 = SBOX[tmp];
      rcon = gmul(rcon, 2);
    }
    w[i] = w[i - 16] ^ t0;
    w[i + 1] = w[i - 15] ^ t1;
    w[i + 2] = w[i - 14] ^ t2;
    w[i + 3] = w[i - 13] ^ t3;
  }
  return w;
})();

function encryptBlock(input) {
  const s = new Uint8Array(16);
  for (let i = 0; i < 16; i++) s[i] = input[i] ^ ROUND_KEYS[i];
  for (let round = 1; round <= 10; round++) {
    for (let i = 0; i < 16; i++) s[i] = SBOX[s[i]];
    let t;
    t = s[1]; s[1] = s[5]; s[5] = s[9]; s[9] = s[13]; s[13] = t;
    t = s[2]; s[2] = s[10]; s[10] = t; t = s[6]; s[6] = s[14]; s[14] = t;
    t = s[15]; s[15] = s[11]; s[11] = s[7]; s[7] = s[3]; s[3] = t;
    if (round < 10) {
      for (let c = 0; c < 16; c += 4) {
        const a0 = s[c], a1 = s[c + 1], a2 = s[c + 2], a3 = s[c + 3];
        s[c] = gmul(a0, 2) ^ gmul(a1, 3) ^ a2 ^ a3;
        s[c + 1] = a0 ^ gmul(a1, 2) ^ gmul(a2, 3) ^ a3;
        s[c + 2] = a0 ^ a1 ^ gmul(a2, 2) ^ gmul(a3, 3);
        s[c + 3] = gmul(a0, 3) ^ a1 ^ a2 ^ gmul(a3, 2);
      }
    }
    for (let i = 0; i < 16; i++) s[i] ^= ROUND_KEYS[round * 16 + i];
  }
  return s;
}

// CFB 加密：data 长度必须是 16 的倍数，iv 固定为 KEY_BYTES。
function cfbEncrypt(data) {
  const out = new Uint8Array(data.length);
  let fb = KEY_BYTES.slice();
  for (let off = 0; off < data.length; off += 16) {
    const ks = encryptBlock(fb);
    for (let i = 0; i < 16; i++) {
      out[off + i] = data[off + i] ^ ks[i];
      fb[i] = out[off + i];
    }
  }
  return out;
}

// CFB 解密：cipher 是密文的前 n 字节（n 可以不是 16 的倍数），还原出对应的明文前缀。
function cfbDecryptPrefix(cipher) {
  const out = new Uint8Array(cipher.length);
  let fb = KEY_BYTES.slice();
  for (let off = 0; off < cipher.length; off += 16) {
    const ks = encryptBlock(fb);
    const end = Math.min(16, cipher.length - off);
    for (let i = 0; i < end; i++) {
      out[off + i] = cipher[off + i] ^ ks[i];
      fb[i] = cipher[off + i];
    }
  }
  return out;
}

const toHex = bytes => Array.from(bytes, b => b.toString(16).padStart(2, '0')).join('');
const fromHex = hex => Uint8Array.from(hex.match(/../g).map(h => parseInt(h, 16)));

// ---------- 地址转换 ----------

// 普通地址 → WebVPN 地址：/{scheme}[-{端口}]/{hex(key)}{host 密文前缀}{path?query#fragment}
function wrap(target) {
  const u = new URL(target);
  const scheme = u.protocol.slice(0, -1).toLowerCase();
  const host = u.hostname;
  const port = u.port ? parseInt(u.port, 10) : -1;
  const defaultPort = scheme === 'https' ? 443 : 80;
  const portPart = port > 0 && port !== defaultPort ? '-' + port : '';
  const padded = host + '0'.repeat((16 - (host.length % 16)) % 16);
  const cipherHex = toHex(cfbEncrypt(new TextEncoder().encode(padded)));
  const enc = toHex(KEY_BYTES) + cipherHex.slice(0, host.length * 2);
  return `${VPN}/${scheme}${portPart}/${enc}${u.pathname}${u.search}${u.hash}`;
}

// WebVPN 地址 → 普通地址。不是本网关的隧道地址时返回 null。
function unwrap(url) {
  const u = new URL(url);
  if (u.origin !== VPN) return null;
  const m = u.pathname.match(/^\/(https?)(?:-(\d+))?\/([0-9a-f]+)(\/.*)?$/i);
  if (!m) return null;
  const [, scheme, port, hexPart, rest] = m;
  if (hexPart.slice(0, 32).toLowerCase() !== toHex(KEY_BYTES)) return null;
  const cipherHex = hexPart.slice(32);
  if (cipherHex.length === 0) return null;
  const host = new TextDecoder().decode(cfbDecryptPrefix(fromHex(cipherHex)));
  const defaultPort = scheme === 'https' ? 443 : 80;
  const portPart = port && Number(port) !== defaultPort ? ':' + port : '';
  return `${scheme}://${host}${portPart}${rest || '/'}${u.search}${u.hash}`;
}

// ---------- 脚本管理器 API（兼容 GM_* 与 GM.* 两种写法） ----------

const GMX = {
  menu: (name, fn) => (typeof GM_registerMenuCommand === 'function'
    ? GM_registerMenuCommand(name, fn)
    : GM.registerMenuCommand(name, fn)),
  get: key => (typeof GM_getValue === 'function' ? GM_getValue(key) : GM.getValue(key)),
  set: (key, value) => (typeof GM_setValue === 'function' ? GM_setValue(key, value) : GM.setValue(key, value)),
  del: key => (typeof GM_deleteValue === 'function' ? GM_deleteValue(key) : GM.deleteValue(key)),
  xhr: options => (typeof GM_xmlhttpRequest === 'function' ? GM_xmlhttpRequest(options) : GM.xmlhttpRequest(options)),
};

// ---------- 菜单命令 ----------

// 网关有没有登录态：未登录时首页会跳到 /login。
function loggedIn() {
  return new Promise(resolve => {
    GMX.xhr({
      method: 'GET',
      url: VPN + '/',
      timeout: 8000,
      onload: r => resolve(!/\/login/.test(r.finalUrl || '')),
      onerror: () => resolve(false),
      ontimeout: () => resolve(false),
    });
  });
}

async function toggle() {
  const current = location.href;

  if (current.startsWith(VPN)) {
    const raw = unwrap(current);
    if (!raw) {
      alert('当前页面不是 WebVPN 隧道地址');
      return;
    }
    location.href = raw;
    return;
  }

  if (location.protocol !== 'http:' && location.protocol !== 'https:') {
    alert('当前页面不支持 WebVPN');
    return;
  }

  const target = wrap(current);
  if (await loggedIn()) {
    GMX.del(PENDING_KEY);
    location.href = target;
  } else {
    // 先去网关登录，登录完成回到网关页面后由下面的逻辑打开目标地址。
    GMX.set(PENDING_KEY, { url: target, at: Date.now() });
    location.href = VPN_LOGIN;
  }
}

GMX.menu(
  location.href.startsWith(VPN) ? '切回直连地址' : '用 WebVPN 打开',
  toggle
);

// ---------- 登录完成后自动打开目标地址 ----------

if (location.hostname === 'webvpn.dlut.edu.cn' && !location.pathname.startsWith('/login')) {
  const pending = GMX.get(PENDING_KEY);
  if (pending && Date.now() - pending.at < PENDING_TTL && pending.url !== location.href) {
    GMX.del(PENDING_KEY);
    location.replace(pending.url);
  }
}
