// Live Play multiplayer client module (Firestore + silent Anonymous Auth)
import { initializeApp } from "https://www.gstatic.com/firebasejs/11.6.1/firebase-app.js";
import {
  getAuth,
  signInAnonymously,
  onAuthStateChanged
} from "https://www.gstatic.com/firebasejs/11.6.1/firebase-auth.js";
import {
  getFirestore,
  initializeFirestore,
  doc,
  collection,
  getDoc,
  getDocFromServer,
  getDocs,
  getDocsFromServer,
  query,
  where,
  orderBy,
  limit,
  setDoc,
  updateDoc,
  deleteDoc,
  writeBatch,
  runTransaction,
  onSnapshot,
  serverTimestamp,
  Timestamp,
  disableNetwork,
  enableNetwork
} from "https://www.gstatic.com/firebasejs/11.6.1/firebase-firestore.js";

const OperationType = {
  CREATE: "create",
  UPDATE: "update",
  DELETE: "delete",
  LIST: "list",
  GET: "get",
  WRITE: "write"
};

const {
  MAX_PLAYERS,
  MAX_BOTS,
  MID_ROUND_MIN_LEFT_SEC = 30,
  VALID_ROOM_CODE_RX: VALID_CODE_RX,
  VALID_WORD_RX,
  VALID_GRID_SIZES,
  VALID_MIN_LENS,
  VALID_TIMER_SECS,
  VALID_BOT_SKILLS,
  LIVE_REACTIONS
} = window.PP_CONST;
const MID_ROUND_MIN_LEFT_MS = MID_ROUND_MIN_LEFT_SEC * 1000;
const CODE_ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789";
const VALID_DATE_KEY_RX = /^20[2-9][0-9]-((0[13578]|1[02])-(0[1-9]|[12][0-9]|3[01])|(0[469]|11)-(0[1-9]|[12][0-9]|30)|02-(0[1-9]|1[0-9]|2[0-9]))$/;
const VALID_REACTION_SET = new Set(LIVE_REACTIONS.map(r => r.id));
function isValidDateKey(dk) {
  if (typeof dk !== "string" || !VALID_DATE_KEY_RX.test(dk)) return false;
  if (dk.slice(5) === "02-29") {
    const year = parseInt(dk.slice(0, 4), 10);
    return (year % 4 === 0 && year % 100 !== 0) || (year % 400 === 0);
  }
  return true;
}
const OPEN_ROOM_MAX_AGE_MS = 20 * 60 * 1000;
const MAX_CLOCK_SYNC_RTT_MS = 8000;
const MAX_CLOCK_OFFSET_MS = 24 * 60 * 60 * 1000;
const FALLBACK_BASE_URL = "https://prestontai.github.io/poggleparty/";

function getPlayingRoomRemainingMs(room, nowMs = getServerNowMs()) {
  if (!room || room.status !== "playing") return 0;
  const startMs = typeof room.roundStartAtMs === "number"
    ? room.roundStartAtMs
    : ((room.roundStartAt && typeof room.roundStartAt.toMillis === "function") ? room.roundStartAt.toMillis() : 0);
  if (startMs <= 0) return 0;
  const timerSec = Number(room.timerSec) || 90;
  const roundEndMs = startMs + (timerSec + 3) * 1000;
  return Math.max(0, Math.min(timerSec * 1000, roundEndMs - nowMs));
}

const state = {
  ready: false,
  initError: null,
  authError: "",
  user: null, // { uid }
  roomCode: "",
  room: null,
  players: [], // sorted player docs filtered to active memberIds, merged with sealed submissions
  clockOffsetMs: 0, // serverNow - Date.now()
  lastError: ""
};

let app = null;
let auth = null;
let db = null;
let authPromise = null;
let initPromise = null;
let unsubRoom = null;
let unsubPlayers = null;
let unsubSubmissions = null;
let submissionsRoomCode = "";
let submissionsBoardNum = -1;
let rawPlayers = [];
let rawSubmissions = [];
const cleanedOrphans = new Set();
const seenMemberIds = new Set();
let clockSyncReq = null; // { startedAtMs, prevUpdatedMs }
let pendingReset = null; // { roundNum, promise }
let lastScorePushAt = 0;
let pendingScoreTimer = null;
let pendingScorePayload = null;
let lastReactionPushAt = 0;
let pendingReactionTimer = null;
let pendingReactionPayload = null;
let lastRoomSnapAt = 0;
let lastStreamSnapAt = 0;
let lastPlayersStreamSnapAt = 0;
let lastStreamReattachAt = 0;
let lastStartError = "";
const STREAM_STALE_REATTACH_MS = 12000;
const STREAM_QUIET_REATTACH_MS = 90000;
let roomRefreshInFlight = null;
let roomRefreshNeedsForceReattach = false;
let networkRecoveryInFlight = null;
let lastNetworkRecoveryAt = 0;
let roomRetryTimer = null;
let activeRoomWrites = 0;
let startRoundInFlight = null;
const listeners = new Set();

function withRoomTimeout(promise, ms = 12000, code = "deadline-exceeded") {
  let timer = null;
  const timeout = new Promise((_, reject) => {
    timer = setTimeout(() => {
      const err = new Error("Room request timed out.");
      err.code = code;
      reject(err);
    }, Math.max(1000, Number(ms) || 12000));
  });
  return Promise.race([promise, timeout]).finally(() => {
    if (timer) clearTimeout(timer);
  });
}

const TRANSIENT_ROOM_ERROR_CODES = new Set([
  "unavailable",
  "deadline-exceeded",
  "aborted",
  "internal",
  "resource-exhausted",
  "unauthenticated",
  "cancelled",
  "unknown"
]);

function isTransientRoomError(err) {
  return !!(err && typeof err.code === "string" && TRANSIENT_ROOM_ERROR_CODES.has(err.code));
}

function recoverFirestoreConnection({ forceTokenRefresh = false } = {}) {
  if (typeof navigator !== "undefined" && navigator.onLine === false) {
    return Promise.resolve({ ok: false, offline: true });
  }
  if (networkRecoveryInFlight) return networkRecoveryInFlight;
  if (!forceTokenRefresh && Date.now() - lastNetworkRecoveryAt < 2500) {
    return Promise.resolve({ ok: true, throttled: true });
  }
  const promise = (async () => {
    try {
      if (auth && auth.currentUser && typeof auth.currentUser.getIdToken === "function") {
        await withRoomTimeout(auth.currentUser.getIdToken(!!forceTokenRefresh), 5000).catch(() => {});
      }
      if (db) {
        try {
          await withRoomTimeout(disableNetwork(db), 3000).catch(() => {});
        } finally {
          await withRoomTimeout(enableNetwork(db), 5000).catch(() => {});
        }
      }
      lastNetworkRecoveryAt = Date.now();
      return { ok: true };
    } catch (_) {
      return { ok: false };
    } finally {
      if (networkRecoveryInFlight === promise) networkRecoveryInFlight = null;
    }
  })();
  networkRecoveryInFlight = promise;
  return promise;
}

function emit() {
  const snap = getState();
  listeners.forEach((fn) => {
    try { fn(snap); } catch (_) {}
  });
}

function getState() {
  return {
    ready: state.ready,
    initError: state.initError,
    authError: state.authError,
    user: state.user ? { ...state.user } : null,
    roomCode: state.roomCode,
    room: state.room ? { ...state.room, memberIds: (state.room.memberIds || []).slice() } : null,
    players: state.players.map((p) => ({
      ...p,
      words: Array.isArray(p.words) ? p.words.slice() : [],
      wordsCsv: typeof p.wordsCsv === "string" ? p.wordsCsv : "",
      hasSubmissionDoc: !!p.hasSubmissionDoc
    })),
    clockOffsetMs: state.clockOffsetMs,
    lastError: state.lastError,
    isHost: !!(state.user && state.room && state.room.hostUid === state.user.uid)
  };
}

function logFirestoreError(error, operationType, path) {
  const u = auth ? auth.currentUser : null;
  const errInfo = {
    error: error instanceof Error ? error.message : String(error),
    operationType,
    path,
    userId: u ? u.uid : null
  };
  console.error("LiveParty Error:", JSON.stringify(errInfo));
  return errInfo.error;
}

function handleFirestoreError(error, operationType, path) {
  const msg = logFirestoreError(error, operationType, path);
  throw new Error(msg);
}

function clampInt(val, min, max, fallback) {
  const n = parseInt(val, 10);
  if (!Number.isFinite(n)) return fallback;
  return Math.max(min, Math.min(max, n));
}

function sanitizeName(name) {
  const ascii = String(name || "You")
    .normalize("NFKD")
    .replace(/[\u0300-\u036f]/g, "")
    .replace(/[^ !#$%()*+,./0-9:;=?@_a-zA-Z{|}~-]/g, "")
    .trim()
    .slice(0, 10);
  return ascii || "You";
}

function sanitizeAvatarId(id) {
  const cleaned = String(id || "shiba_pup").trim().replace(/[^a-zA-Z0-9_-]/g, "").slice(0, 32);
  return cleaned || "shiba_pup";
}

const FALLBACK_VALID_FLAIRS = new Set(["", "hard_10", "hard_100", "daily_5", "daily_50"]);
function sanitizeFlair(raw) {
  if (typeof AvatarStore !== "undefined" && typeof AvatarStore.sanitizeFlair === "function") {
    return AvatarStore.sanitizeFlair(raw);
  }
  const s = typeof raw === "string" ? raw.trim() : "";
  return FALLBACK_VALID_FLAIRS.has(s) ? s : "";
}

function parseWordsCsv(csv) {
  if (typeof csv !== "string" || !csv) return [];
  const seen = new Set();
  const out = [];
  const parts = csv.split(",");
  for (let i = 0; i < parts.length && out.length < 400; i++) {
    const w = parts[i].toLowerCase().trim();
    if (VALID_WORD_RX.test(w) && !seen.has(w)) {
      seen.add(w);
      out.push(w);
    }
  }
  return out;
}

function encodeWordsCsv(words, minLen = 3) {
  const minL = VALID_MIN_LENS.includes(Number(minLen)) ? Number(minLen) : 3;
  const seen = new Set();
  const out = [];
  const arr = Array.isArray(words) ? words : [];
  for (let i = 0; i < arr.length && out.length < 400; i++) {
    const w = String(arr[i] || "").toLowerCase().trim();
    if (w.length >= minL && VALID_WORD_RX.test(w) && !seen.has(w)) {
      seen.add(w);
      out.push(w);
    }
  }
  let csv = out.join(",");
  while (csv.length > 10000 && out.length > 0) {
    out.pop();
    csv = out.join(",");
  }
  return { csv, count: out.length };
}

function getSubmitWindowCutoffMs(room) {
  if (!room || room.status === "lobby") return 0;
  const startMs = (room.roundStartAt && typeof room.roundStartAt.toMillis === "function")
    ? room.roundStartAt.toMillis()
    : 0;
  const finMs = (room.finishedAt && typeof room.finishedAt.toMillis === "function")
    ? room.finishedAt.toMillis()
    : 0;
  const timerSec = Number(room.timerSec) || 90;
  const maxRoundMs = startMs > 0 ? startMs + (timerSec + 25) * 1000 : 0;
  let cutoffMs = maxRoundMs;
  if (room.status === "finished" && finMs > 0) {
    const maxFinMs = finMs + 15000;
    cutoffMs = maxRoundMs > 0 ? Math.min(maxRoundMs, maxFinMs) : maxFinMs;
  }
  return cutoffMs;
}

function isLocalSubmitWindowClosed(room) {
  if (!room || room.status === "lobby") return true;
  if (room.status !== "finished" && room.status !== "playing") return false;
  const cutoffMs = getSubmitWindowCutoffMs(room);
  return cutoffMs > 0 && getServerNowMs() > cutoffMs + 1000;
}

function getSubmitWindowRemainingMs(room) {
  const cutoffMs = getSubmitWindowCutoffMs(room);
  return cutoffMs > 0 ? Math.max(0, cutoffMs - getServerNowMs()) : 0;
}

function beginSelfClockSync() {
  const myUid = auth && auth.currentUser ? auth.currentUser.uid : "";
  const myDoc = myUid ? rawPlayers.find((p) => p && p.uid === myUid) : null;
  const prevUpdatedMs = (myDoc && myDoc.updatedAt && typeof myDoc.updatedAt.toMillis === "function")
    ? myDoc.updatedAt.toMillis()
    : 0;
  clockSyncReq = { startedAtMs: Date.now(), prevUpdatedMs };
}

function rebuildActivePlayers() {
  const memberSet = state.room && Array.isArray(state.room.memberIds)
    ? new Set(state.room.memberIds)
    : null;
  const curBoard = state.room ? (Number(state.room.boardNum) || 0) : 0;
  const subMap = new Map();
  for (let i = 0; i < rawSubmissions.length; i++) {
    const s = rawSubmissions[i];
    if (s && typeof s.uid === "string" && curBoard >= 1 && Number(s.boardNum) === curBoard) {
      subMap.set(s.uid, s);
    }
  }
  const filtered = (memberSet
    ? rawPlayers.filter((p) => p && typeof p.uid === "string" && memberSet.has(p.uid))
    : rawPlayers.slice()
  ).map((p) => {
    const sub = subMap.get(p.uid);
    const hasSubmissionDoc = !!sub;
    const rawReaction = typeof p.reaction === "string" ? p.reaction : "";
    const safeReaction = VALID_REACTION_SET.has(rawReaction) ? rawReaction : "";
    const safeReactionRound = Number(p.reactionRound) || 0;
    return {
      ...p,
      reaction: safeReaction,
      reactionRound: safeReaction ? safeReactionRound : 0,
      wordsCsv: hasSubmissionDoc ? (sub.wordsCsv || "") : "",
      words: hasSubmissionDoc ? parseWordsCsv(sub.wordsCsv) : [],
      hasSubmissionDoc
    };
  });
  filtered.sort((a, b) => {
    if (state.room && a.uid === state.room.hostUid) return -1;
    if (state.room && b.uid === state.room.hostUid) return 1;
    return String(a.name || "").localeCompare(String(b.name || ""));
  });
  state.players = filtered;
}

function generateRoomCode(len = 6) {
  let out = "";
  if (typeof crypto !== "undefined" && crypto.getRandomValues) {
    const buf = new Uint8Array(len);
    crypto.getRandomValues(buf);
    for (let i = 0; i < len; i++) out += CODE_ALPHABET[buf[i] % CODE_ALPHABET.length];
    return out;
  }
  for (let i = 0; i < len; i++) out += CODE_ALPHABET[Math.floor(Math.random() * CODE_ALPHABET.length)];
  return out;
}

function randomHex(len = 8) {
  if (typeof crypto !== "undefined" && crypto.getRandomValues) {
    const buf = new Uint8Array(Math.ceil(len / 2));
    crypto.getRandomValues(buf);
    return Array.from(buf).map((b) => b.toString(16).padStart(2, "0")).join("").slice(0, len);
  }
  return Math.random().toString(16).slice(2, 2 + len).padEnd(len, "0");
}

function parseRoomInput(raw) {
  const text = String(raw || "").trim();
  if (!text) return null;
  if (text.includes("room=")) {
    let search = "";
    try {
      if (/^https?:\/\//i.test(text)) {
        search = new URL(text).search;
      } else {
        const qIdx = text.indexOf("?");
        search = qIdx >= 0 ? text.slice(qIdx) : ("?" + text.slice(text.indexOf("room=")));
      }
    } catch (_) {
      search = "?" + text.slice(text.indexOf("room="));
    }
    const params = new URLSearchParams(search);
    const code = String(params.get("room") || "").toUpperCase().replace(/[^A-Z0-9]/g, "");
    return VALID_CODE_RX.test(code) ? code : null;
  }
  const bare = text.toUpperCase().replace(/[^A-Z0-9]/g, "");
  return VALID_CODE_RX.test(bare) ? bare : null;
}

function getBaseShareUrl() {
  try {
    if (window.location.protocol === "http:" || window.location.protocol === "https:") {
      return window.location.origin + window.location.pathname;
    }
  } catch (_) {}
  return FALLBACK_BASE_URL;
}

function getShareUrl() {
  if (!state.roomCode) return getBaseShareUrl();
  const params = new URLSearchParams();
  params.set("room", state.roomCode);
  return `${getBaseShareUrl()}?${params.toString()}`;
}

function getServerNowMs() {
  return Date.now() + state.clockOffsetMs;
}

function detachSubmissionsListener(preserveData = false) {
  if (unsubSubmissions) {
    try { unsubSubmissions(); } catch (_) {}
    unsubSubmissions = null;
  }
  submissionsRoomCode = "";
  submissionsBoardNum = -1;
  if (!preserveData) rawSubmissions = [];
}

function attachSubmissionsListener(roomCode) {
  if (!auth || !auth.currentUser || !state.room || state.room.roomCode !== roomCode) return;
  const curBoard = Number(state.room.boardNum) || 0;
  if (curBoard < 1) return;
  if (unsubSubmissions && submissionsRoomCode === roomCode && submissionsBoardNum === curBoard) return;
  detachSubmissionsListener();
  submissionsRoomCode = roomCode;
  submissionsBoardNum = curBoard;
  const subsCol = collection(db, "rooms", roomCode, "submissions");
  unsubSubmissions = onSnapshot(
    subsCol,
    (snap) => {
      if (state.roomCode !== roomCode) return;
      const list = [];
      snap.forEach((d) => {
        const sd = d.data() || {};
        list.push({ ...sd, uid: sd.uid || d.id });
      });
      rawSubmissions = list;
      rebuildActivePlayers();
      emit();
    },
    (err) => {
      if (err && err.code === "permission-denied") {
        detachSubmissionsListener();
        return;
      }
      logFirestoreError(err, OperationType.LIST, `rooms/${roomCode}/submissions`);
    }
  );
}

function maybeAttachSubmissions(roomCode) {
  if (!auth || !auth.currentUser || !state.room || state.room.roomCode !== roomCode) return;
  const curBoard = Number(state.room.boardNum) || 0;
  if (curBoard < 1 || state.room.status === "lobby") {
    if (unsubSubmissions) detachSubmissionsListener();
    return;
  }
  if (submissionsBoardNum !== -1 && submissionsBoardNum !== curBoard) {
    detachSubmissionsListener();
  }
  const myUid = auth.currentUser.uid;
  const myDoc = rawPlayers.find((p) => p && p.uid === myUid);
  const iSubmitted = !!(myDoc && Number(myDoc.submittedRound) === curBoard);
  if (iSubmitted || isLocalSubmitWindowClosed(state.room)) {
    attachSubmissionsListener(roomCode);
  }
}

function detachRoomListeners(preserveClockSync = false, preserveData = false) {
  if (roomRetryTimer) {
    clearTimeout(roomRetryTimer);
    roomRetryTimer = null;
  }
  if (pendingScoreTimer) {
    clearTimeout(pendingScoreTimer);
    pendingScoreTimer = null;
  }
  pendingScorePayload = null;
  if (pendingReactionTimer) {
    clearTimeout(pendingReactionTimer);
    pendingReactionTimer = null;
  }
  pendingReactionPayload = null;
  pendingReset = null;
  if (!preserveClockSync) clockSyncReq = null;
  if (unsubRoom) {
    try { unsubRoom(); } catch (_) {}
    unsubRoom = null;
  }
  if (unsubPlayers) {
    try { unsubPlayers(); } catch (_) {}
    unsubPlayers = null;
  }
  detachSubmissionsListener(preserveData);
  if (!preserveData) {
    lastStreamSnapAt = 0;
    lastPlayersStreamSnapAt = 0;
    lastStreamReattachAt = 0;
    lastStartError = "";
    roomRefreshInFlight = null;
    roomRefreshNeedsForceReattach = false;
    rawPlayers = [];
    cleanedOrphans.clear();
    seenMemberIds.clear();
  }
}

function attachRoomListeners(roomCode, { preserveClockSync = false, preserveData = false } = {}) {
  detachRoomListeners(preserveClockSync, preserveData);
  if (!auth || !auth.currentUser) return;
  lastStreamReattachAt = Date.now();

  const roomRef = doc(db, "rooms", roomCode);
  const playersCol = collection(db, "rooms", roomCode, "players");

  unsubRoom = onSnapshot(
    roomRef,
    { includeMetadataChanges: true },
    (snap) => {
      if (!snap.exists()) {
        if (snap.metadata && snap.metadata.fromCache) return;
        detachRoomListeners();
        state.roomCode = "";
        state.room = null;
        state.players = [];
        state.lastError = "Room was closed.";
        emit();
        return;
      }
      const data = snap.data();
      if (auth.currentUser && Array.isArray(data.memberIds) && !data.memberIds.includes(auth.currentUser.uid)) {
        if (snap.metadata && snap.metadata.fromCache) return;
        detachRoomListeners();
        state.roomCode = "";
        state.room = null;
        state.players = [];
        emit();
        return;
      }
      if (!snap.metadata || (!snap.metadata.fromCache && !snap.metadata.hasPendingWrites)) {
        const now = Date.now();
        lastRoomSnapAt = now;
        lastStreamSnapAt = now;
      }
      const sameRoom = state.roomCode === roomCode && !state.lastError && !hasRoomStateChanged(state.room, data);
      if (sameRoom) return;
      state.roomCode = roomCode;
      state.room = data;
      state.lastError = "";

      if (Array.isArray(data.memberIds)) {
        const memberSet = new Set(data.memberIds);
        data.memberIds.forEach((m) => {
          if (typeof m === "string" && m) {
            seenMemberIds.add(m);
            cleanedOrphans.delete(m);
          }
        });
        if (auth.currentUser && data.hostUid === auth.currentUser.uid && data.status === "lobby") {
          seenMemberIds.forEach((pid) => {
            if (!memberSet.has(pid) && !cleanedOrphans.has(pid)) {
              cleanedOrphans.add(pid);
              deleteDoc(doc(db, "rooms", roomCode, "players", pid)).catch(() => {
                cleanedOrphans.delete(pid);
              });
              deleteDoc(doc(db, "rooms", roomCode, "submissions", pid)).catch(() => {});
            }
          });
        }
      }

      maybeAttachSubmissions(roomCode);
      rebuildActivePlayers();
      emit();
    },
    (err) => {
      const errCode = err && err.code ? err.code : "";
      const isTransient = isTransientRoomError(err);
      if (isTransient && state.roomCode === roomCode) {
        console.warn("LiveParty room stream interrupted, re-syncing:", errCode);
        if (!roomRetryTimer) {
          roomRetryTimer = setTimeout(() => {
            roomRetryTimer = null;
            if (state.roomCode === roomCode) {
              refreshRoomState({
                includeSubmissions: true,
                reattachIfStale: true,
                forceReattach: true,
                recoverNetwork: errCode === "unauthenticated" || errCode === "unavailable" || errCode === "deadline-exceeded",
                forceTokenRefresh: errCode === "unauthenticated"
              }).catch(() => {});
            }
          }, 1200);
        }
        return;
      }
      const msg = logFirestoreError(err, OperationType.GET, `rooms/${roomCode}`);
      detachRoomListeners();
      state.roomCode = "";
      state.room = null;
      state.players = [];
      state.lastError = msg || "Lost connection to room.";
      emit();
    }
  );

  unsubPlayers = onSnapshot(
    playersCol,
    { includeMetadataChanges: true },
    (snap) => {
      if (snap.empty && snap.metadata && snap.metadata.fromCache && rawPlayers.length > 0) return;
      if (!snap.metadata || (!snap.metadata.fromCache && !snap.metadata.hasPendingWrites)) {
        lastPlayersStreamSnapAt = Date.now();
      }
      const list = [];
      const myUid = auth && auth.currentUser ? auth.currentUser.uid : "";
      const isHostNow = !!(
        state.room
        && state.room.roomCode === roomCode
        && myUid
        && state.room.hostUid === myUid
        && Array.isArray(state.room.memberIds)
      );
      const memberSet = isHostNow ? new Set(state.room.memberIds) : null;
      const inLobby = !!(state.room && state.room.status === "lobby");
      const nowMs = getServerNowMs();

      snap.forEach((d) => {
        const pd = d.data() || {};
        list.push(pd);
        const pid = typeof pd.uid === "string" && pd.uid ? pd.uid : d.id;
        if (pid) seenMemberIds.add(pid);

        // Calibrate clockOffsetMs strictly from a fresh server-confirmed write made by this client
        if (
          clockSyncReq
          && d.id === myUid
          && !snap.metadata.hasPendingWrites
          && !snap.metadata.fromCache
          && pd.updatedAt
          && typeof pd.updatedAt.toMillis === "function"
        ) {
          const updatedMs = pd.updatedAt.toMillis();
          const rttMs = Date.now() - clockSyncReq.startedAtMs;
          if (updatedMs > 0 && updatedMs !== clockSyncReq.prevUpdatedMs) {
            if (rttMs >= 0 && rttMs <= MAX_CLOCK_SYNC_RTT_MS) {
              const sampleOffset = updatedMs - (clockSyncReq.startedAtMs + Math.round(rttMs / 2));
              if (Number.isFinite(sampleOffset) && Math.abs(sampleOffset) <= MAX_CLOCK_OFFSET_MS) {
                state.clockOffsetMs = sampleOffset;
              }
            }
            clockSyncReq = null;
          }
        }

        if (isHostNow) {
          const updatedMs = (pd.updatedAt && typeof pd.updatedAt.toMillis === "function")
            ? pd.updatedAt.toMillis()
            : 0;
          if (pid && !memberSet.has(pid) && !cleanedOrphans.has(pid) && (updatedMs === 0 || nowMs - updatedMs > 10000)) {
            cleanedOrphans.add(pid);
            deleteDoc(doc(db, "rooms", roomCode, "players", pid)).catch(() => {
              cleanedOrphans.delete(pid);
            });
            if (inLobby) {
              deleteDoc(doc(db, "rooms", roomCode, "submissions", pid)).catch(() => {});
            }
          }
        }
      });
      const unchanged = rawPlayers.length > 0 && buildPlayersFullSig(list) === buildPlayersFullSig(rawPlayers);
      rawPlayers = list;
      if (unchanged && state.players.length > 0) return;
      maybeAttachSubmissions(roomCode);
      rebuildActivePlayers();
      emit();
    },
    (err) => {
      // Ignore expected permission denial right after leaving/removal
      if (err && err.code === "permission-denied" && !state.roomCode) return;
      const errCode = err && err.code ? err.code : "";
      const isTransient = isTransientRoomError(err);
      if (isTransient && state.roomCode === roomCode) {
        console.warn("LiveParty players stream interrupted, re-syncing:", errCode);
        if (!roomRetryTimer) {
          roomRetryTimer = setTimeout(() => {
            roomRetryTimer = null;
            if (state.roomCode === roomCode) {
              refreshRoomState({
                includeSubmissions: true,
                reattachIfStale: true,
                forceReattach: true,
                recoverNetwork: errCode === "unauthenticated" || errCode === "unavailable" || errCode === "deadline-exceeded",
                forceTokenRefresh: errCode === "unauthenticated"
              }).catch(() => {});
            }
          }, 1200);
        }
        return;
      }
      logFirestoreError(err, OperationType.LIST, `rooms/${roomCode}/players`);
    }
  );
}

function hasSignedInUser() {
  return !!(auth && auth.currentUser);
}

async function ensureAnonymousSession(opts = {}) {
  const silent = !!(opts && opts.silent);
  if (silent && typeof navigator !== "undefined" && navigator.onLine === false) {
    return { ok: false, offline: true };
  }
  if (!auth && initPromise) {
    try { await initPromise; } catch (_) {}
  }
  if (!auth) {
    return silent
      ? { ok: false, silent: true }
      : { ok: false, message: "Live Play is still loading. Please try again." };
  }
  if (auth.currentUser) {
    if (!silent && state.authError) {
      state.authError = "";
      emit();
    }
    return { ok: true, uid: auth.currentUser.uid };
  }
  if (!authPromise) {
    authPromise = (async () => {
      try {
        const cred = await signInAnonymously(auth);
        state.user = { uid: cred.user.uid };
        state.authError = "";
        state.lastError = "";
        emit();
        return { ok: true, uid: cred.user.uid };
      } catch (err) {
        const code = err && err.code ? err.code : "";
        let message = "Could not connect to Live Play right now.";
        if (code === "auth/operation-not-allowed" || code === "auth/admin-restricted-operation") {
          message = "Anonymous guest access is not enabled yet — enable Anonymous Sign-In in project Authentication settings.";
        } else if (code === "auth/network-request-failed") {
          message = "Could not reach Live Play servers — check your internet connection.";
        }
        return { ok: false, message };
      } finally {
        authPromise = null;
      }
    })();
  }

  const res = await authPromise;
  if (!res.ok && !silent) {
    state.authError = res.message;
    emit();
  }
  return silent && !res.ok ? { ok: false, silent: true } : res;
}

async function createRoom(opts = {}) {
  const session = await ensureAnonymousSession();
  if (!session.ok || !auth || !auth.currentUser) {
    return { ok: false, message: session.message || "Could not connect to Live Play." };
  }
  if (state.roomCode) {
    try { await leaveRoom(); } catch (_) {}
  }

  const uid = auth.currentUser.uid;
  const gridSize = VALID_GRID_SIZES.includes(Number(opts.gridSize)) ? Number(opts.gridSize) : 4;
  const minLen = VALID_MIN_LENS.includes(Number(opts.minLen)) ? Number(opts.minLen) : 3;
  const timerSec = VALID_TIMER_SECS.includes(Number(opts.timerSec)) ? Number(opts.timerSec) : 90;
  const botCount = clampInt(opts.botCount, 0, MAX_BOTS, 0);
  const botSkill = VALID_BOT_SKILLS.includes(opts.botSkill) ? opts.botSkill : "sharp";
  const isPublic = opts.isPublic !== false;
  const tzOffsetMin = clampInt(
    opts.tzOffsetMin !== undefined ? opts.tzOffsetMin : new Date().getTimezoneOffset(),
    -840,
    840,
    0
  );
  const name = sanitizeName(opts.name);
  const avatarId = sanitizeAvatarId(opts.avatarId);
  const flair = sanitizeFlair(opts.flair !== undefined ? opts.flair : getLocalAvatarProfile().flair);

  let code = "";
  let roomRef = null;
  let roomDoc = null;
  for (let attempt = 0; attempt < 5; attempt++) {
    const candidate = generateRoomCode(6);
    const ref = doc(db, "rooms", candidate);
    const docData = {
      roomCode: candidate,
      hostUid: uid,
      memberIds: [uid],
      status: "lobby",
      boardNum: 0,
      roundSeed: "",
      roundStartAt: Timestamp.fromMillis(0),
      finishedAt: Timestamp.fromMillis(0),
      gridSize,
      minLen,
      timerSec,
      botCount,
      botSkill,
      isPublic,
      tzOffsetMin,
      createdAt: serverTimestamp(),
      updatedAt: serverTimestamp()
    };
    let created = false;
    for (let netAttempt = 0; netAttempt < 2; netAttempt++) {
      try {
        await withRoomTimeout(setDoc(ref, docData), 10000);
        code = candidate;
        roomRef = ref;
        roomDoc = docData;
        created = true;
        break;
      } catch (err) {
        if (err && (err.code === "permission-denied" || err.code === "already-exists")) {
          // Collision with an existing room (create rejected because rules forbid overwriting)
          break;
        }
        if (netAttempt === 0 && isTransientRoomError(err)) {
          await recoverFirestoreConnection({ forceTokenRefresh: !!(err && err.code === "unauthenticated") }).catch(() => {});
          continue;
        }
        handleFirestoreError(err, OperationType.CREATE, `rooms/${candidate}`);
      }
    }
    if (created) break;
  }
  if (!code || !roomRef || !roomDoc) {
    return { ok: false, message: "Could not allocate a room code. Please retry." };
  }

  const playerRef = doc(db, "rooms", code, "players", uid);
  const playerDoc = {
    uid,
    name,
    avatarId,
    flair,
    roundNum: 0,
    liveScore: 0,
    liveWordCount: 0,
    submittedRound: 0,
    updatedAt: serverTimestamp()
  };

  let playerCreated = false;
  for (let netAttempt = 0; netAttempt < 2; netAttempt++) {
    beginSelfClockSync();
    try {
      await withRoomTimeout(setDoc(playerRef, playerDoc), 10000);
      playerCreated = true;
      break;
    } catch (err) {
      clockSyncReq = null;
      if (netAttempt === 0 && isTransientRoomError(err)) {
        await recoverFirestoreConnection({ forceTokenRefresh: !!(err && err.code === "unauthenticated") }).catch(() => {});
        continue;
      }
      if (!playerCreated) {
        try { await deleteDoc(roomRef); } catch (_) {}
      }
      handleFirestoreError(err, OperationType.CREATE, `rooms/${code}/players/${uid}`);
    }
  }

  state.roomCode = code;
  state.room = { ...roomDoc, createdAt: Timestamp.now(), updatedAt: Timestamp.now() };
  rawPlayers = [{ ...playerDoc, updatedAt: Timestamp.now() }];
  rebuildActivePlayers();
  attachRoomListeners(code, { preserveClockSync: true });
  upsertMyProfile({ name, avatarId, flair }).catch(() => {});
  emit();
  return { ok: true, roomCode: code };
}

async function joinRoom(rawCodeOrUrl, profile = {}, opts = {}) {
  const silent = !!(opts && opts.silent);
  const reportErr = (err, op, path) => {
    const msg = err instanceof Error ? err.message : String(err);
    if (silent) {
      const safePath = String(path || "").replace(/(\/players\/)[^/]+/, "$1self");
      console.warn(`LiveParty silent ${op} skipped (${safePath}):`, (err && err.code) || "error");
      return msg;
    }
    return logFirestoreError(err, op, path);
  };
  const code = parseRoomInput(rawCodeOrUrl);
  if (!code) {
    return { ok: false, message: "Enter a valid 6-character room code or invite link." };
  }
  const session = await ensureAnonymousSession();
  if (!session.ok || !auth || !auth.currentUser) {
    return { ok: false, message: session.message || "Could not connect to Live Play." };
  }

  if (state.roomCode && state.roomCode !== code) {
    try { await leaveRoom(); } catch (_) {}
  }

  const uid = auth.currentUser.uid;
  const roomRef = doc(db, "rooms", code);
  let joinOutcome;
  for (let attempt = 0; attempt < 2; attempt++) {
    try {
      joinOutcome = await withRoomTimeout(
        runTransaction(db, async (tx) => {
          const snap = await tx.get(roomRef);
          if (!snap.exists()) {
            return { ok: false, message: `Room ${code} was not found.` };
          }
          const data = snap.data();
          const members = Array.isArray(data.memberIds) ? data.memberIds : [];
          const alreadyMember = members.includes(uid);

          if (!alreadyMember) {
            if (data.status === "lobby") {
              // Always joinable while room has space
            } else if (data.status === "playing") {
              // Defer exact 30s cutoff to server rules when client clock hasn't calibrated yet
              const remMs = getPlayingRoomRemainingMs(data, getServerNowMs());
              const minLocalMs = state.clockOffsetMs !== 0 ? (MID_ROUND_MIN_LEFT_MS - 2000) : -30000;
              if (remMs < minLocalMs) {
                return { ok: false, message: `Room ${code} has under ${MID_ROUND_MIN_LEFT_SEC}s left in this round — wait for the next round.` };
              }
            } else {
              return { ok: false, message: `Room ${code} is finishing a round — wait a moment for the next round.` };
            }
            if (members.length >= MAX_PLAYERS) {
              return { ok: false, message: `Room ${code} is full (${MAX_PLAYERS}/${MAX_PLAYERS} players).` };
            }
            const nextMembers = members.concat([uid]);
            tx.update(roomRef, {
              memberIds: nextMembers,
              updatedAt: serverTimestamp()
            });
            return { ok: true, alreadyMember: false, room: { ...data, memberIds: nextMembers } };
          }
          return { ok: true, alreadyMember: true, room: data };
        }),
        12000
      );
      break;
    } catch (err) {
      if (attempt === 0 && isTransientRoomError(err)) {
        await recoverFirestoreConnection({ forceTokenRefresh: !!(err && err.code === "unauthenticated") }).catch(() => {});
        continue;
      }
      if (err && err.code === "permission-denied") {
        return { ok: false, message: `Room ${code} has under ${MID_ROUND_MIN_LEFT_SEC}s left or isn't accepting players right now.` };
      }
      return { ok: false, message: reportErr(err, OperationType.UPDATE, `rooms/${code}`) };
    }
  }

  if (!joinOutcome || !joinOutcome.ok) {
    return joinOutcome || { ok: false, message: `Could not join room ${code}.` };
  }

  const isPlayingJoin = joinOutcome.room.status === "playing";
  const joinBoardNum = isPlayingJoin ? (clampInt(joinOutcome.room.boardNum, 0, 999, 0)) : 0;
  const playerRef = doc(db, "rooms", code, "players", uid);
  const joinFlair = sanitizeFlair(profile.flair !== undefined ? profile.flair : getLocalAvatarProfile().flair);
  const playerDoc = {
    uid,
    name: sanitizeName(profile.name),
    avatarId: sanitizeAvatarId(profile.avatarId),
    flair: joinFlair,
    roundNum: joinBoardNum,
    liveScore: 0,
    liveWordCount: 0,
    submittedRound: 0,
    updatedAt: serverTimestamp()
  };
  let seededPlayer = { ...playerDoc, updatedAt: null };
  try {
    const syncPlayerViaGetDoc = async () => {
      const existingPlayer = await getDoc(playerRef);
      beginSelfClockSync();
      if (existingPlayer.exists()) {
        const prevData = existingPlayer.data() || {};
        const patch = {
          name: playerDoc.name,
          avatarId: playerDoc.avatarId,
          flair: playerDoc.flair,
          updatedAt: serverTimestamp()
        };
        if (isPlayingJoin && !joinOutcome.alreadyMember) {
          patch.roundNum = joinBoardNum;
          patch.liveScore = 0;
          patch.liveWordCount = 0;
          patch.submittedRound = 0;
        }
        await updateDoc(playerRef, patch);
        seededPlayer = { ...prevData, ...patch, uid, updatedAt: prevData.updatedAt || null };
      } else {
        await setDoc(playerRef, playerDoc);
      }
    };

    if (!isPlayingJoin && !joinOutcome.alreadyMember) {
      beginSelfClockSync();
      try {
        await setDoc(playerRef, playerDoc);
      } catch (directErr) {
        if (directErr && directErr.code === "permission-denied") {
          // Stale orphan player doc exists from a prior session — read & update safely
          await syncPlayerViaGetDoc();
        } else {
          throw directErr;
        }
      }
    } else {
      await syncPlayerViaGetDoc();
    }
  } catch (err) {
    clockSyncReq = null;
    // Roll back membership if player doc creation fails for a new joiner
    if (!joinOutcome.alreadyMember) {
      try {
        await runTransaction(db, async (tx) => {
          const snap = await tx.get(roomRef);
          if (!snap.exists()) return;
          const fresh = snap.data();
          const remaining = (Array.isArray(fresh.memberIds) ? fresh.memberIds : []).filter((m) => m !== uid);
          if (remaining.length === 0) {
            tx.delete(roomRef);
          } else if (fresh.hostUid === uid) {
            tx.update(roomRef, { hostUid: remaining[0], memberIds: remaining, updatedAt: serverTimestamp() });
          } else {
            tx.update(roomRef, { memberIds: remaining, updatedAt: serverTimestamp() });
          }
        });
      } catch (_) {}
    }
    return { ok: false, message: reportErr(err, OperationType.WRITE, `rooms/${code}/players/${uid}`) };
  }

  state.roomCode = code;
  state.room = joinOutcome.room;
  rawPlayers = [seededPlayer];
  rebuildActivePlayers();
  attachRoomListeners(code, { preserveClockSync: true });
  upsertMyProfile({ name: playerDoc.name, avatarId: playerDoc.avatarId, flair: playerDoc.flair }).catch(() => {});
  emit();
  return { ok: true, roomCode: code };
}

async function leaveRoom() {
  const code = state.roomCode;
  const uid = auth && auth.currentUser ? auth.currentUser.uid : "";
  const prevRoom = state.room;
  const prevRawPlayers = rawPlayers.slice();
  const prevSeen = Array.from(seenMemberIds);
  detachRoomListeners();
  state.roomCode = "";
  state.room = null;
  state.players = [];
  emit();

  if (!code || !uid) return;

  // If sole host is closing the room, clear any known non-member orphan docs before deleting the room
  if (
    prevRoom
    && prevRoom.hostUid === uid
    && Array.isArray(prevRoom.memberIds)
    && prevRoom.memberIds.length === 1
    && prevRoom.memberIds[0] === uid
  ) {
    const memberSet = new Set(prevRoom.memberIds);
    const candidateOrphans = new Set(prevSeen);
    for (let i = 0; i < prevRawPlayers.length; i++) {
      const pid = prevRawPlayers[i] && typeof prevRawPlayers[i].uid === "string" ? prevRawPlayers[i].uid : "";
      if (pid) candidateOrphans.add(pid);
    }
    for (const pid of candidateOrphans) {
      if (pid && !memberSet.has(pid)) {
        try { await deleteDoc(doc(db, "rooms", code, "players", pid)); } catch (_) {}
        try { await deleteDoc(doc(db, "rooms", code, "submissions", pid)); } catch (_) {}
      }
    }
  }

  const roomRef = doc(db, "rooms", code);
  const playerRef = doc(db, "rooms", code, "players", uid);
  const subRef = doc(db, "rooms", code, "submissions", uid);
  try {
    const leaveOutcome = await runTransaction(db, async (tx) => {
      const freshSnap = await tx.get(roomRef);
      if (!freshSnap.exists()) return "gone";
      const fresh = freshSnap.data();
      const members = Array.isArray(fresh.memberIds) ? fresh.memberIds : [];
      if (!members.includes(uid)) return "not_member";
      const remaining = members.filter((m) => m !== uid);
      if (remaining.length === 0) {
        tx.delete(playerRef);
        tx.delete(subRef);
        tx.delete(roomRef);
        return "deleted_room";
      }
      if (fresh.hostUid === uid) {
        tx.update(roomRef, {
          hostUid: remaining[0],
          memberIds: remaining,
          updatedAt: serverTimestamp()
        });
      } else {
        tx.update(roomRef, {
          memberIds: remaining,
          updatedAt: serverTimestamp()
        });
      }
      return "left";
    });

    if (leaveOutcome === "left" || leaveOutcome === "gone" || leaveOutcome === "not_member") {
      try { await deleteDoc(playerRef); } catch (_) {}
      if (leaveOutcome === "gone") {
        try { await deleteDoc(subRef); } catch (_) {}
      }
    }
  } catch (err) {
    logFirestoreError(err, OperationType.UPDATE, `rooms/${code}`);
  }
}

async function updateRoomSettings(patch = {}) {
  if (!state.roomCode || !state.room || !auth || !auth.currentUser) return;
  if (state.room.hostUid !== auth.currentUser.uid) return;
  if (state.room.status !== "lobby") return;

  const next = { updatedAt: serverTimestamp() };
  if (VALID_GRID_SIZES.includes(Number(patch.gridSize))) next.gridSize = Number(patch.gridSize);
  if (VALID_MIN_LENS.includes(Number(patch.minLen))) next.minLen = Number(patch.minLen);
  if (VALID_TIMER_SECS.includes(Number(patch.timerSec))) next.timerSec = Number(patch.timerSec);
  if (patch.botCount !== undefined) next.botCount = clampInt(patch.botCount, 0, MAX_BOTS, 0);
  if (VALID_BOT_SKILLS.includes(patch.botSkill)) next.botSkill = patch.botSkill;

  const code = state.roomCode;
  const roomRef = doc(db, "rooms", code);
  for (let attempt = 0; attempt < 2; attempt++) {
    try {
      await withRoomTimeout(updateDoc(roomRef, next), 8000);
      return;
    } catch (err) {
      const errCode = err && err.code ? err.code : "";
      if (attempt === 0 && isTransientRoomError(err) && state.roomCode === code) {
        await recoverFirestoreConnection({ forceTokenRefresh: errCode === "unauthenticated" }).catch(() => {});
        continue;
      }
      if (errCode === "permission-denied" && state.roomCode === code) {
        refreshRoomState({ includeSubmissions: false, reattachIfStale: true, forceReattach: true }).catch(() => {});
      }
      logFirestoreError(err, OperationType.UPDATE, `rooms/${code}`);
      return;
    }
  }
}

function getLocalAvatarProfile() {
  try {
    if (typeof AvatarStore !== "undefined") {
      const name = typeof AvatarStore.getNickname === "function" ? AvatarStore.getNickname() : "You";
      const avatarId = typeof AvatarStore.getCurrent === "function" ? AvatarStore.getCurrent().id : "shiba_pup";
      const flair = typeof AvatarStore.getFlair === "function" ? AvatarStore.getFlair() : "";
      return { name: sanitizeName(name), avatarId: sanitizeAvatarId(avatarId), flair: sanitizeFlair(flair) };
    }
  } catch (_) {}
  return { name: "You", avatarId: "shiba_pup", flair: "" };
}

const PROFILE_CACHE_TTL_MS = 10 * 60 * 1000;
const profileCache = new Map(); // uid -> { name, avatarId, flair, ts }

async function upsertMyProfile(profile = {}) {
  if (!auth || !auth.currentUser || !db) return { ok: false };
  const uid = auth.currentUser.uid;
  const localProf = getLocalAvatarProfile();
  const safeName = sanitizeName(profile.name !== undefined ? profile.name : localProf.name);
  const safeAvatarId = sanitizeAvatarId(profile.avatarId !== undefined ? profile.avatarId : localProf.avatarId);
  const safeFlair = sanitizeFlair(profile.flair !== undefined ? profile.flair : localProf.flair);
  profileCache.set(uid, { name: safeName, avatarId: safeAvatarId, flair: safeFlair, ts: Date.now() });
  try {
    await setDoc(doc(db, "profiles", uid), {
      uid,
      name: safeName,
      avatarId: safeAvatarId,
      flair: safeFlair,
      updatedAt: serverTimestamp()
    });
    return { ok: true, uid, name: safeName, avatarId: safeAvatarId, flair: safeFlair };
  } catch (_) {
    return { ok: false };
  }
}

async function fetchProfilesByUids(uids) {
  const out = new Map();
  if (!db || !auth || !auth.currentUser || !Array.isArray(uids)) return out;
  const now = Date.now();
  const toFetch = [];
  const seen = new Set();
  for (let i = 0; i < uids.length && seen.size < 100; i++) {
    const u = typeof uids[i] === "string" ? uids[i].trim() : "";
    if (!u || seen.has(u)) continue;
    seen.add(u);
    const cached = profileCache.get(u);
    if (cached && (now - cached.ts) < PROFILE_CACHE_TTL_MS) {
      out.set(u, { name: cached.name, avatarId: cached.avatarId, flair: cached.flair || "" });
    } else {
      toFetch.push(u);
    }
  }
  if (!toFetch.length) return out;
  const snaps = await Promise.all(
    toFetch.map((u) => getDoc(doc(db, "profiles", u)).catch(() => null))
  );
  const fetchedAt = Date.now();
  snaps.forEach((snap, idx) => {
    if (snap && snap.exists()) {
      const data = snap.data() || {};
      const entry = {
        name: sanitizeName(data.name || "Player"),
        avatarId: sanitizeAvatarId(data.avatarId || "shiba_pup"),
        flair: sanitizeFlair(data.flair || "")
      };
      profileCache.set(toFetch[idx], { ...entry, ts: fetchedAt });
      out.set(toFetch[idx], entry);
    }
  });
  return out;
}

function resolveDailyEntriesWithProfiles(entries, profilesByUid) {
  return window.DailyLeaderboardUI.resolveWithProfiles(entries, profilesByUid).map((e) => ({
    ...e,
    name: sanitizeName(e.name),
    avatarId: sanitizeAvatarId(e.avatarId),
    flair: sanitizeFlair(e.flair)
  }));
}

async function updateMyProfile(profile = {}) {
  if (!auth || !auth.currentUser || !db) return;
  const uid = auth.currentUser.uid;
  const localProf = getLocalAvatarProfile();
  const safeName = sanitizeName(profile.name !== undefined ? profile.name : localProf.name);
  const safeAvatarId = sanitizeAvatarId(profile.avatarId !== undefined ? profile.avatarId : localProf.avatarId);
  const safeFlair = sanitizeFlair(profile.flair !== undefined ? profile.flair : localProf.flair);
  upsertMyProfile({ name: safeName, avatarId: safeAvatarId, flair: safeFlair }).catch(() => {});
  if (!state.roomCode) return;
  const playerRef = doc(db, "rooms", state.roomCode, "players", uid);
  beginSelfClockSync();
  try {
    await updateDoc(playerRef, {
      name: safeName,
      avatarId: safeAvatarId,
      flair: safeFlair,
      updatedAt: serverTimestamp()
    });
  } catch (_) {
    clockSyncReq = null;
  }
}

async function startRound(isRematch = false) {
  lastStartError = "";
  if (!state.roomCode || !state.room || !auth || !auth.currentUser || !db) return false;
  if (typeof navigator !== "undefined" && navigator.onLine === false) {
    lastStartError = "offline";
    return false;
  }
  const code = state.roomCode;
  const uid = auth.currentUser.uid;
  if (state.room.hostUid !== uid) {
    lastStartError = "not-host";
    return false;
  }
  if (startRoundInFlight) return startRoundInFlight;

  const roomRef = doc(db, "rooms", code);
  const initialBaselineBoardNum = Number(state.room.boardNum) || 0;
  const attemptedSeeds = new Set();

  const applyStartedRoom = (roomData, { isFallback = false } = {}) => {
    try {
      if (state.roomCode !== code || !roomData) return;
      state.room = roomData;
      state.lastError = "";
      if (!isFallback) lastRoomSnapAt = Date.now();
      maybeAttachSubmissions(code);
      rebuildActivePlayers();
      emit();
      if (isFallback) {
        setTimeout(() => {
          if (state.roomCode === code) {
            refreshRoomState({ includeSubmissions: false, reattachIfStale: true }).catch(() => {});
          }
        }, 1500);
      } else {
        const now = Date.now();
        if (!lastStreamSnapAt || now - lastStreamSnapAt > STREAM_STALE_REATTACH_MS) {
          attachRoomListeners(code, { preserveClockSync: true, preserveData: true });
        }
      }
    } catch (_) {}
  };

  const pullFreshRoomDirect = async (timeoutMs = 5000) => {
    try {
      const freshSnap = await withRoomTimeout(getDocFromServer(roomRef), timeoutMs);
      if (freshSnap && freshSnap.exists()) return freshSnap.data();
    } catch (_) {}
    return null;
  };

  const checkAdoptedOnServer = async (timeoutMs = 5000) => {
    if (state.roomCode === code && isStartedRoundAdoptable(state.room, initialBaselineBoardNum, uid, attemptedSeeds)) {
      applyStartedRoom(state.room);
      return true;
    }
    const fresh = await pullFreshRoomDirect(timeoutMs);
    if (fresh && state.roomCode === code && isStartedRoundAdoptable(fresh, initialBaselineBoardNum, uid, attemptedSeeds)) {
      applyStartedRoom(fresh);
      return true;
    }
    return false;
  };

  const runStartTx = () => withRoomTimeout(
    runTransaction(
      db,
      async (tx) => {
        const snap = await tx.get(roomRef);
        if (!snap.exists()) return { ok: false, reason: "room-closed" };
        const fresh = snap.data();
        if (fresh.hostUid !== uid) return { ok: false, reason: "not-host", fresh };
        if (fresh.status === "playing") {
          if (isStartedRoundAdoptable(fresh, initialBaselineBoardNum, uid, attemptedSeeds)) {
            return { ok: true, alreadyStarted: true, fresh };
          }
          return { ok: false, reason: "needs-finish", fresh };
        }
        const totalSlots = (Array.isArray(fresh.memberIds) ? fresh.memberIds.length : 0)
          + clampInt(fresh.botCount, 0, MAX_BOTS, 0);
        if (totalSlots < 2) return { ok: false, reason: "need-players", fresh };
        const curNum = Number(fresh.boardNum) || 0;
        if (curNum >= 999) return { ok: false, reason: "round-limit", fresh };
        const nextBoardNum = Math.min(999, curNum + 1);
        const nextSeed = (isRematch && fresh.roundSeed)
          ? fresh.roundSeed
          : `${code}|${nextBoardNum}|${randomHex(8)}`;
        attemptedSeeds.add(nextSeed);
        const committedBase = {
          ...fresh,
          status: "playing",
          boardNum: nextBoardNum,
          roundSeed: nextSeed
        };
        tx.update(roomRef, {
          status: "playing",
          boardNum: nextBoardNum,
          roundSeed: nextSeed,
          roundStartAt: serverTimestamp(),
          updatedAt: serverTimestamp()
        });
        return { ok: true, boardNum: nextBoardNum, roundSeed: nextSeed, committedBase };
      },
      { maxAttempts: 3 }
    ),
    15000
  );

  const promise = (async () => {
    activeRoomWrites++;
    try {
      detachSubmissionsListener(true);
      for (let attempt = 0; attempt < 2; attempt++) {
        if (state.roomCode !== code || !auth || !auth.currentUser || auth.currentUser.uid !== uid) {
          return false;
        }
        if (isStartedRoundAdoptable(state.room, initialBaselineBoardNum, uid, attemptedSeeds)) {
          applyStartedRoom(state.room);
          lastStartError = "";
          return true;
        }

        let txRes = null;
        let txErr = null;
        try {
          txRes = await runStartTx();
          if (txRes && txRes.reason === "needs-finish") {
            if (isStartedRoundAdoptable(txRes.fresh, initialBaselineBoardNum, uid, attemptedSeeds)) {
              txRes = { ok: true, alreadyStarted: true, fresh: txRes.fresh };
            } else {
              const finOk = await finishRoomRound();
              if (finOk) {
                txRes = await runStartTx();
              } else {
                if (attempt === 0) {
                  await recoverFirestoreConnection().catch(() => {});
                  if (await checkAdoptedOnServer(5000)) {
                    lastStartError = "";
                    return true;
                  }
                  continue;
                }
                if (await checkAdoptedOnServer(4000)) {
                  lastStartError = "";
                  return true;
                }
                maybeAttachSubmissions(code);
                lastStartError = "finish-failed";
                return false;
              }
            }
          }
        } catch (err) {
          txErr = err;
        }

        if (txErr) {
          if (await checkAdoptedOnServer(5000)) {
            lastStartError = "";
            return true;
          }
          const errCode = txErr && txErr.code ? txErr.code : "";
          if (attempt === 0 && (isTransientRoomError(txErr) || errCode === "permission-denied" || errCode === "failed-precondition")) {
            await recoverFirestoreConnection({ forceTokenRefresh: errCode === "unauthenticated" }).catch(() => {});
            if (await checkAdoptedOnServer(5000)) {
              lastStartError = "";
              return true;
            }
            continue;
          }
          await withRoomTimeout(enableNetwork(db), 3000).catch(() => {});
          if (await checkAdoptedOnServer(4000)) {
            lastStartError = "";
            return true;
          }
          maybeAttachSubmissions(code);
          lastStartError = errCode || "error";
          logFirestoreError(txErr, OperationType.UPDATE, `rooms/${code}`);
          return false;
        }

        if (!txRes || !txRes.ok) {
          const definitiveFail = !!(
            txRes
            && (txRes.reason === "room-closed"
              || txRes.reason === "not-host"
              || txRes.reason === "need-players"
              || txRes.reason === "round-limit")
          );
          if (!definitiveFail && await checkAdoptedOnServer(4000)) {
            lastStartError = "";
            return true;
          }
          if (state.roomCode === code) {
            if (txRes && txRes.reason === "room-closed") {
              detachRoomListeners();
              state.roomCode = "";
              state.room = null;
              state.players = [];
              state.lastError = "Room was closed.";
              emit();
            } else if (txRes && txRes.fresh) {
              state.room = txRes.fresh;
              maybeAttachSubmissions(code);
              rebuildActivePlayers();
              emit();
            } else {
              maybeAttachSubmissions(code);
            }
          }
          lastStartError = (txRes && txRes.reason) || "error";
          return false;
        }

        // Post-commit delivery is isolated outside the transaction catch block so
        // no post-commit refresh or listener hiccup can ever trigger retry or false failure.
        if (state.roomCode === code) {
          if (txRes.fresh && isStartedRoundAdoptable(txRes.fresh, initialBaselineBoardNum, uid, attemptedSeeds)) {
            applyStartedRoom(txRes.fresh);
          } else if (isStartedRoundAdoptable(state.room, initialBaselineBoardNum, uid, attemptedSeeds)) {
            applyStartedRoom(state.room);
          } else {
            const minBoardNum = Number(txRes.boardNum) || (initialBaselineBoardNum + 1);
            let pulled = await pullFreshRoomDirect(5000);
            if (!pulled || (Number(pulled.boardNum) || 0) < minBoardNum) {
              await withRoomTimeout(enableNetwork(db), 3000).catch(() => {});
              pulled = await pullFreshRoomDirect(4000);
            }
            if (pulled && (Number(pulled.boardNum) || 0) >= minBoardNum && pulled.status === "playing") {
              applyStartedRoom(pulled);
            } else if (txRes.committedBase) {
              const approxTs = Timestamp.fromMillis(Math.max(1000, Math.round(getServerNowMs())));
              applyStartedRoom({ ...txRes.committedBase, roundStartAt: approxTs, updatedAt: approxTs }, { isFallback: true });
            }
          }
        }
        lastStartError = "";
        return true;
      }
      if (await checkAdoptedOnServer(4000)) {
        lastStartError = "";
        return true;
      }
      maybeAttachSubmissions(code);
      return false;
    } finally {
      activeRoomWrites = Math.max(0, activeRoomWrites - 1);
      if (startRoundInFlight === promise) startRoundInFlight = null;
    }
  })();

  startRoundInFlight = promise;
  return promise;
}

async function resetMyRoundDoc(roundNum) {
  if (pendingReactionTimer) {
    clearTimeout(pendingReactionTimer);
    pendingReactionTimer = null;
  }
  pendingReactionPayload = null;
  if (!state.roomCode || !auth || !auth.currentUser) return;
  const uid = auth.currentUser.uid;
  const safeRound = clampInt(roundNum, 0, 999, 0);
  const playerRef = doc(db, "rooms", state.roomCode, "players", uid);
  const startedOwnSync = !clockSyncReq;
  if (startedOwnSync) beginSelfClockSync();
  const promise = updateDoc(playerRef, {
    roundNum: safeRound,
    liveScore: 0,
    liveWordCount: 0,
    submittedRound: 0,
    updatedAt: serverTimestamp()
  }).catch(() => {
    if (startedOwnSync) clockSyncReq = null;
  });
  pendingReset = { roundNum: safeRound, promise };
  try {
    await promise;
  } finally {
    if (pendingReset && pendingReset.promise === promise) pendingReset = null;
  }
}

function sendReaction(reactionId) {
  if (!state.roomCode || !state.room || !auth || !auth.currentUser || !db) return;
  const curBoard = Number(state.room.boardNum) || 0;
  if (curBoard < 1) return;
  const uid = auth.currentUser.uid;
  const idx = rawPlayers.findIndex((p) => p && p.uid === uid);
  const myDoc = idx >= 0 ? rawPlayers[idx] : null;
  const mySubmitted = !!(myDoc && Number(myDoc.submittedRound) === curBoard);
  const canReact = state.room.status === "finished"
    || (state.room.status === "playing" && (mySubmitted || isLocalSubmitWindowClosed(state.room)));
  if (!canReact) return;

  const rawId = String(reactionId || "").trim();
  const safeReaction = VALID_REACTION_SET.has(rawId) ? rawId : "";
  const safeRound = safeReaction ? curBoard : 0;
  const targetCode = state.roomCode;
  const prevReaction = myDoc && typeof myDoc.reaction === "string" ? myDoc.reaction : "";
  const prevReactionRound = myDoc ? (Number(myDoc.reactionRound) || 0) : 0;

  // Optimistic local update for instant podium feedback
  if (idx >= 0) {
    rawPlayers[idx] = {
      ...rawPlayers[idx],
      reaction: safeReaction,
      reactionRound: safeRound
    };
    rebuildActivePlayers();
    emit();
  }

  pendingReactionPayload = {
    roomCode: targetCode,
    uid,
    boardNum: curBoard,
    reaction: safeReaction,
    reactionRound: safeRound,
    prevReaction,
    prevReactionRound
  };

  const flush = async () => {
    if (pendingReactionTimer) {
      clearTimeout(pendingReactionTimer);
      pendingReactionTimer = null;
    }
    const payload = pendingReactionPayload;
    pendingReactionPayload = null;
    if (
      !payload
      || !state.roomCode
      || state.roomCode !== payload.roomCode
      || !state.room
      || state.room.status === "lobby"
      || Number(state.room.boardNum) !== payload.boardNum
      || !auth
      || !auth.currentUser
      || auth.currentUser.uid !== payload.uid
      || !db
    ) {
      return;
    }
    lastReactionPushAt = Date.now();
    const playerRef = doc(db, "rooms", payload.roomCode, "players", payload.uid);
    try {
      await updateDoc(playerRef, {
        reaction: payload.reaction,
        reactionRound: payload.reactionRound,
        updatedAt: serverTimestamp()
      });
    } catch (err) {
      console.warn("LiveParty reaction update skipped:", (err && err.code) || "error");
      if (
        !pendingReactionPayload
        && state.roomCode === payload.roomCode
        && auth
        && auth.currentUser
        && auth.currentUser.uid === payload.uid
      ) {
        const curIdx = rawPlayers.findIndex((p) => p && p.uid === payload.uid);
        if (
          curIdx >= 0
          && (rawPlayers[curIdx].reaction || "") === payload.reaction
          && (Number(rawPlayers[curIdx].reactionRound) || 0) === payload.reactionRound
        ) {
          rawPlayers[curIdx] = {
            ...rawPlayers[curIdx],
            reaction: payload.prevReaction,
            reactionRound: payload.prevReactionRound
          };
          rebuildActivePlayers();
          emit();
        }
      }
    }
  };

  const REACTION_THROTTLE_MS = 800;
  const elapsed = Date.now() - lastReactionPushAt;
  if (elapsed < 0 || elapsed >= REACTION_THROTTLE_MS) {
    flush();
  } else if (!pendingReactionTimer) {
    pendingReactionTimer = setTimeout(flush, REACTION_THROTTLE_MS - elapsed);
  }
}

function pushLiveScore(roundNum, score, wordCount) {
  if (!state.roomCode || !auth || !auth.currentUser) return;
  const safeCount = clampInt(wordCount, 0, 400, 0);
  pendingScorePayload = {
    roundNum: clampInt(roundNum, 0, 999, 0),
    liveScore: clampInt(score, 0, safeCount * 24, 0),
    liveWordCount: safeCount
  };
  const now = Date.now();
  const elapsed = now - lastScorePushAt;
  const flush = async () => {
    if (pendingScoreTimer) {
      clearTimeout(pendingScoreTimer);
      pendingScoreTimer = null;
    }
    const payload = pendingScorePayload;
    pendingScorePayload = null;
    if (!payload || !state.roomCode || !auth || !auth.currentUser) return;
    if (pendingReset && pendingReset.roundNum === payload.roundNum) {
      await pendingReset.promise.catch(() => {});
    }
    if (!state.roomCode || !auth || !auth.currentUser) return;
    lastScorePushAt = Date.now();
    const uid = auth.currentUser.uid;
    const playerRef = doc(db, "rooms", state.roomCode, "players", uid);
    try {
      await updateDoc(playerRef, {
        ...payload,
        updatedAt: serverTimestamp()
      });
    } catch (_) {}
  };

  const LIVE_SCORE_THROTTLE_MS = 5000;
  if (elapsed >= LIVE_SCORE_THROTTLE_MS) {
    flush();
  } else if (!pendingScoreTimer) {
    pendingScoreTimer = setTimeout(flush, LIVE_SCORE_THROTTLE_MS - elapsed);
  }
}

async function submitFinalWords(roundNum, words, score) {
  if (pendingScoreTimer) {
    clearTimeout(pendingScoreTimer);
    pendingScoreTimer = null;
  }
  pendingScorePayload = null;
  if (!state.roomCode || !auth || !auth.currentUser) return false;
  const code = state.roomCode;
  const uid = auth.currentUser.uid;
  const safeRound = clampInt(roundNum, 0, 999, 0);
  if (pendingReset && pendingReset.roundNum === safeRound) {
    await pendingReset.promise.catch(() => {});
  }
  if (!state.roomCode || state.roomCode !== code || !auth || !auth.currentUser || auth.currentUser.uid !== uid) {
    return false;
  }
  const minLen = state.room && VALID_MIN_LENS.includes(Number(state.room.minLen)) ? Number(state.room.minLen) : 3;
  const { csv, count } = encodeWordsCsv(words, minLen);
  const safeScore = count === 0 ? 0 : clampInt(score, 0, count * 24, 0);
  const playerRef = doc(db, "rooms", code, "players", uid);
  const subRef = doc(db, "rooms", code, "submissions", uid);

  const retryBackoffMs = [450, 800, 1200, 1800, 2400];
  activeRoomWrites++;
  try {
    for (let attempt = 0; attempt < 6; attempt++) {
      if (!auth || !auth.currentUser || auth.currentUser.uid !== uid || state.roomCode !== code) {
        return false;
      }
      try {
        const batch = writeBatch(db);
        batch.set(subRef, {
          uid,
          boardNum: safeRound,
          wordsCsv: csv,
          wordCount: count,
          score: safeScore,
          updatedAt: serverTimestamp()
        });
        batch.update(playerRef, {
          roundNum: safeRound,
          liveScore: safeScore,
          liveWordCount: count,
          submittedRound: safeRound,
          updatedAt: serverTimestamp()
        });
        await withRoomTimeout(batch.commit(), 8000);
        attachSubmissionsListener(code);
        return true;
      } catch (err) {
        const errCode = err && err.code ? err.code : "";
        const isRetryable = [
          "permission-denied",
          "unavailable",
          "aborted",
          "deadline-exceeded",
          "resource-exhausted",
          "unauthenticated",
          "internal"
        ].includes(errCode);
        if (isRetryable) {
          // Abort immediately on non-transient denials or closed rooms
          if (!state.room || state.room.roomCode !== code || Number(state.room.boardNum) !== safeRound || state.room.status === "lobby") {
            return false;
          }
          const myDoc = rawPlayers.find((p) => p && p.uid === uid);
          if (myDoc && Number(myDoc.submittedRound) === safeRound) {
            attachSubmissionsListener(code);
            return true;
          }
          if (isLocalSubmitWindowClosed(state.room)) {
            attachSubmissionsListener(code);
            return false;
          }
          if (attempt < 5) {
            // If host ended early and finishRoomRound hasn't committed yet, retry transitioning room status too
            if (errCode === "permission-denied" && state.room.hostUid === uid && state.room.status === "playing") {
              await finishRoomRound().catch(() => {});
            }
            if (["deadline-exceeded", "unavailable", "unauthenticated", "internal"].includes(errCode)) {
              await recoverFirestoreConnection({ forceTokenRefresh: errCode === "unauthenticated" }).catch(() => {});
            }
            const delayMs = retryBackoffMs[attempt] || 1800;
            await new Promise((resolve) => setTimeout(resolve, delayMs));
            continue;
          }
        }
        logFirestoreError(err, OperationType.WRITE, `rooms/${code}/submissions/${uid}`);
        return false;
      }
    }
    return false;
  } finally {
    activeRoomWrites = Math.max(0, activeRoomWrites - 1);
  }
}

async function finishRoomRound() {
  if (!state.roomCode || !auth || !auth.currentUser || !db) return false;
  const code = state.roomCode;
  const uid = auth.currentUser.uid;
  const roomRef = doc(db, "rooms", code);
  activeRoomWrites++;
  try {
    for (let attempt = 0; attempt < 2; attempt++) {
      if (state.roomCode !== code || !auth || !auth.currentUser || auth.currentUser.uid !== uid) return false;
      try {
        const res = await withRoomTimeout(
          runTransaction(db, async (tx) => {
            const snap = await tx.get(roomRef);
            if (!snap.exists()) return { ok: false, reason: "room-closed" };
            const fresh = snap.data();
            if (fresh.hostUid !== uid) return { ok: false, reason: "not-host" };
            if (fresh.status === "finished" || fresh.status === "lobby") {
              return { ok: true, alreadyDone: true };
            }
            const startMs = timestampMs(fresh.roundStartAt);
            const elapsedMs = startMs > 0 ? (getServerNowMs() - startMs) : 99999;
            if (startMs > 0 && elapsedMs < 2200) {
              return {
                ok: false,
                reason: "too-early",
                waitMs: clampInt(2300 - Math.max(0, elapsedMs), 300, 2500, 1200)
              };
            }
            tx.update(roomRef, {
              status: "finished",
              finishedAt: serverTimestamp(),
              updatedAt: serverTimestamp()
            });
            return { ok: true };
          }),
          8000
        );
        if (res && res.ok) return true;
        if (res && res.reason === "too-early" && attempt === 0) {
          await new Promise((resolve) => setTimeout(resolve, res.waitMs || 1200));
          continue;
        }
        return false;
      } catch (err) {
        const errCode = err && err.code ? err.code : "";
        if (attempt === 0 && (isTransientRoomError(err) || errCode === "permission-denied")) {
          if (errCode === "permission-denied") {
            await new Promise((resolve) => setTimeout(resolve, 1500));
          } else {
            await recoverFirestoreConnection({ forceTokenRefresh: errCode === "unauthenticated" }).catch(() => {});
          }
          continue;
        }
        logFirestoreError(err, OperationType.UPDATE, `rooms/${code}`);
        return false;
      }
    }
    return false;
  } finally {
    activeRoomWrites = Math.max(0, activeRoomWrites - 1);
  }
}

async function returnToRoomLobby() {
  if (!state.roomCode || !auth || !auth.currentUser || !db) return false;
  const code = state.roomCode;
  const uid = auth.currentUser.uid;
  const roomRef = doc(db, "rooms", code);
  activeRoomWrites++;
  try {
    for (let attempt = 0; attempt < 2; attempt++) {
      if (state.roomCode !== code || !auth || !auth.currentUser || auth.currentUser.uid !== uid) return false;
      try {
        const res = await withRoomTimeout(
          runTransaction(db, async (tx) => {
            const snap = await tx.get(roomRef);
            if (!snap.exists()) return { ok: false, reason: "room-closed" };
            const fresh = snap.data();
            if (fresh.hostUid !== uid) return { ok: false, reason: "not-host" };
            if (fresh.status === "lobby") return { ok: true, alreadyDone: true };
            if (fresh.status === "playing") {
              const startMs = timestampMs(fresh.roundStartAt);
              const elapsedMs = startMs > 0 ? (getServerNowMs() - startMs) : 99999;
              if (startMs > 0 && elapsedMs < 2200) {
                return {
                  ok: false,
                  reason: "too-early",
                  waitMs: clampInt(2300 - Math.max(0, elapsedMs), 300, 2500, 1200)
                };
              }
            }
            tx.update(roomRef, {
              status: "lobby",
              updatedAt: serverTimestamp()
            });
            return { ok: true };
          }),
          8000
        );
        if (res && res.reason === "too-early" && attempt === 0) {
          await new Promise((resolve) => setTimeout(resolve, res.waitMs || 1200));
          continue;
        }
        if (res && res.ok) {
          const now = Date.now();
          if (state.roomCode === code && (!lastStreamSnapAt || now - lastStreamSnapAt > STREAM_STALE_REATTACH_MS)) {
            refreshRoomState({ includeSubmissions: false, reattachIfStale: true, forceReattach: true }).catch(() => {});
          }
          return true;
        }
        return false;
      } catch (err) {
        const errCode = err && err.code ? err.code : "";
        if (attempt === 0 && (isTransientRoomError(err) || errCode === "permission-denied")) {
          if (errCode === "permission-denied") {
            await new Promise((resolve) => setTimeout(resolve, 1500));
          } else {
            await recoverFirestoreConnection({ forceTokenRefresh: errCode === "unauthenticated" }).catch(() => {});
          }
          continue;
        }
        logFirestoreError(err, OperationType.UPDATE, `rooms/${code}`);
        return false;
      }
    }
    return false;
  } finally {
    activeRoomWrites = Math.max(0, activeRoomWrites - 1);
  }
}

function subscribe(fn) {
  if (typeof fn !== "function") return () => {};
  listeners.add(fn);
  try { fn(getState()); } catch (_) {}
  return () => listeners.delete(fn);
}

function rankDailyEntries(entries, myUid = "") {
  return window.DailyLeaderboardUI.rankEntries(entries, myUid);
}

function dailyLbError(message) {
  return { ok: false, entries: [], total: 0, myUid: "", myRank: 0, myEntry: null, message };
}

async function submitDailyScore({ dateKey, score, wordCount, longest, name, avatarId, flair } = {}) {
  const dk = String(dateKey || "").trim();
  if (!isValidDateKey(dk)) {
    return { ok: false, message: "Invalid daily date key." };
  }
  const session = await ensureAnonymousSession();
  if (!session.ok || !auth || !auth.currentUser || !db) {
    return { ok: false, offline: true, message: session.message || "Daily rankings unavailable offline." };
  }
  const uid = auth.currentUser.uid;
  const safeName = sanitizeName(name);
  const safeAvatarId = sanitizeAvatarId(avatarId);
  const safeFlair = sanitizeFlair(flair !== undefined ? flair : getLocalAvatarProfile().flair);
  const safeWordCount = clampInt(wordCount, 0, 200, 0);
  const rawLongest = String(longest || "").toLowerCase().replace(/[^a-z]/g, "").slice(0, 18);
  let safeScore = 0;
  let safeLongest = "";
  if (safeWordCount > 0) {
    safeLongest = rawLongest.length >= 3 ? rawLongest : "word";
    const maxPts = Math.min(800, safeWordCount * 8, safeWordCount * Math.max(1, safeLongest.length - 2));
    safeScore = clampInt(score, safeWordCount, maxPts, safeWordCount);
  }

  try {
    await upsertMyProfile({ name: safeName, avatarId: safeAvatarId, flair: safeFlair });
    const ref = doc(db, "dailyScores", dk, "entries", uid);
    const existing = await getDoc(ref);
    if (existing.exists()) {
      return { ok: true, alreadySubmitted: true, uid };
    }
    await setDoc(ref, {
      uid,
      dateKey: dk,
      score: safeScore,
      wordCount: safeWordCount,
      longest: safeLongest,
      createdAt: serverTimestamp()
    });
    return { ok: true, alreadySubmitted: false, uid };
  } catch (_) {
    return { ok: false, message: "Could not sync score right now." };
  }
}

async function fetchDailyLeaderboard(dateKey, maxEntries = 50) {
  const dk = String(dateKey || "").trim();
  if (!isValidDateKey(dk)) {
    return dailyLbError("Invalid daily date key.");
  }
  const session = await ensureAnonymousSession();
  if (!session.ok || !auth || !auth.currentUser || !db) {
    return dailyLbError(session.message || "Daily rankings unavailable offline.");
  }
  try {
    const cap = clampInt(maxEntries, 1, 100, 50);
    const myUid = auth.currentUser.uid;
    const q = query(collection(db, "dailyScores", dk, "entries"), orderBy("score", "desc"), limit(cap));
    const snap = await getDocs(q);
    const rawList = [];
    snap.forEach((d) => {
      const data = d.data() || {};
      const createdAtMs = (data.createdAt && typeof data.createdAt.toMillis === "function")
        ? data.createdAt.toMillis()
        : 0;
      rawList.push({
        uid: typeof data.uid === "string" && data.uid ? data.uid : d.id,
        dateKey: typeof data.dateKey === "string" ? data.dateKey : dk,
        score: Number(data.score) || 0,
        wordCount: Number(data.wordCount) || 0,
        longest: typeof data.longest === "string" ? data.longest : "",
        createdAtMs
      });
    });
    const preRanked = rankDailyEntries(rawList, myUid);
    let myFallbackEntry = null;
    if (!preRanked.myEntry && myUid) {
      const mySnap = await getDoc(doc(db, "dailyScores", dk, "entries", myUid)).catch(() => null);
      if (mySnap && mySnap.exists()) {
        const data = mySnap.data() || {};
        myFallbackEntry = {
          uid: typeof data.uid === "string" && data.uid ? data.uid : myUid,
          dateKey: typeof data.dateKey === "string" ? data.dateKey : dk,
          score: Number(data.score) || 0,
          wordCount: Number(data.wordCount) || 0,
          longest: typeof data.longest === "string" ? data.longest : "",
          createdAtMs: (data.createdAt && typeof data.createdAt.toMillis === "function") ? data.createdAt.toMillis() : 0,
          rank: 0
        };
      }
    }
    const profileUids = [];
    preRanked.entries.slice(0, 10).forEach((e) => {
      if (e && e.uid) profileUids.push(e.uid);
    });
    if (myUid && !profileUids.includes(myUid) && (preRanked.myEntry || myFallbackEntry)) {
      profileUids.push(myUid);
    }
    const profileMap = await fetchProfilesByUids(profileUids);
    const resolved = resolveDailyEntriesWithProfiles(preRanked.entries, profileMap);
    const myEntry = preRanked.myEntry
      ? (resolved.find((e) => e.uid === myUid) || null)
      : (myFallbackEntry ? (resolveDailyEntriesWithProfiles([myFallbackEntry], profileMap)[0] || null) : null);
    return {
      ok: true,
      dateKey: dk,
      entries: resolved,
      total: resolved.length,
      myUid,
      myRank: preRanked.myRank,
      myEntry
    };
  } catch (_) {
    return dailyLbError("Could not load Daily Ranking right now.");
  }
}

async function checkFinalizedDailyWinner(dateKey) {
  const dk = String(dateKey || "").trim();
  if (!isValidDateKey(dk)) return { ok: false, dateKey: dk };
  const session = await ensureAnonymousSession({ silent: true });
  if (!session || !session.ok || !auth || !auth.currentUser || !db) {
    return { ok: false, dateKey: dk, offline: true };
  }
  try {
    const myUid = auth.currentUser.uid;
    const q = query(collection(db, "dailyScores", dk, "entries"), orderBy("score", "desc"), limit(5));
    const snap = await getDocs(q);
    const rawList = [];
    snap.forEach((d) => {
      const data = d.data() || {};
      const createdAtMs = (data.createdAt && typeof data.createdAt.toMillis === "function")
        ? data.createdAt.toMillis()
        : 0;
      rawList.push({
        uid: typeof data.uid === "string" && data.uid ? data.uid : d.id,
        dateKey: typeof data.dateKey === "string" ? data.dateKey : dk,
        score: Number(data.score) || 0,
        wordCount: Number(data.wordCount) || 0,
        longest: typeof data.longest === "string" ? data.longest : "",
        createdAtMs
      });
    });
    const preRanked = rankDailyEntries(rawList, myUid);
    return {
      ok: true,
      dateKey: dk,
      myUid,
      myRank: preRanked.myRank,
      isFirst: preRanked.myRank === 1,
      topCount: preRanked.entries.length
    };
  } catch (_) {
    return { ok: false, dateKey: dk };
  }
}

function sortAndFilterOpenRooms(rooms, opts = {}) {
  const nowMs = opts.nowMs !== undefined ? Number(opts.nowMs) : Date.now();
  const myTz = opts.myTzOffsetMin !== undefined ? Number(opts.myTzOffsetMin) : new Date().getTimezoneOffset();
  const myUid = typeof opts.myUid === "string" ? opts.myUid : "";
  const maxAgeMs = opts.maxAgeMs !== undefined ? Number(opts.maxAgeMs) : OPEN_ROOM_MAX_AGE_MS;
  const minPlayingLeftMs = opts.minPlayingLeftMs !== undefined ? Number(opts.minPlayingLeftMs) : MID_ROUND_MIN_LEFT_MS;
  const list = Array.isArray(rooms) ? rooms : [];

  const filtered = [];
  for (let i = 0; i < list.length; i++) {
    const r = list[i];
    if (!r || (r.status !== "lobby" && r.status !== "playing") || r.isPublic !== true) continue;
    const members = Array.isArray(r.memberIds) ? r.memberIds : [];
    if (myUid && members.includes(myUid)) continue;
    const humanCount = members.length;
    const botCount = clampInt(r.botCount, 0, MAX_BOTS, 0);
    const totalSlots = humanCount + botCount;
    if (humanCount >= MAX_PLAYERS) continue;
    const updatedAtMs = Number(r.updatedAtMs) || 0;
    let roundStartAtMs = 0;
    let roundLeftSec = 0;
    if (r.status === "lobby") {
      if (updatedAtMs <= 0 || (nowMs - updatedAtMs) > maxAgeMs) continue;
    } else {
      roundStartAtMs = typeof r.roundStartAtMs === "number"
        ? r.roundStartAtMs
        : ((r.roundStartAt && typeof r.roundStartAt.toMillis === "function") ? r.roundStartAt.toMillis() : 0);
      const remMs = getPlayingRoomRemainingMs({ ...r, roundStartAtMs }, nowMs);
      if (remMs < minPlayingLeftMs) continue;
      roundLeftSec = Math.floor(remMs / 1000);
    }
    filtered.push({
      roomCode: String(r.roomCode || ""),
      hostUid: String(r.hostUid || ""),
      hostName: typeof r.hostName === "string" ? r.hostName : "",
      hostAvatarId: typeof r.hostAvatarId === "string" ? r.hostAvatarId : "",
      hostFlair: sanitizeFlair(r.hostFlair),
      status: r.status,
      roundStartAtMs,
      roundLeftSec,
      memberIds: members.slice(),
      humanCount,
      botCount,
      totalSlots,
      gridSize: Number(r.gridSize) || 4,
      minLen: Number(r.minLen) || 3,
      timerSec: Number(r.timerSec) || 90,
      botSkill: typeof r.botSkill === "string" ? r.botSkill : "sharp",
      isPublic: true,
      tzOffsetMin: clampInt(r.tzOffsetMin, -840, 840, 0),
      updatedAtMs
    });
  }

  filtered.sort((a, b) => {
    const aDist = Math.abs(a.tzOffsetMin - myTz);
    const bDist = Math.abs(b.tzOffsetMin - myTz);
    if (aDist !== bDist) return aDist - bDist;
    if (b.updatedAtMs !== a.updatedAtMs) return b.updatedAtMs - a.updatedAtMs;
    return a.roomCode.localeCompare(b.roomCode);
  });
  return filtered;
}

function buildOpenRoomsQuery(status, cap) {
  return query(
    collection(db, "rooms"),
    where("status", "==", status),
    where("isPublic", "==", true),
    orderBy("updatedAt", "desc"),
    limit(cap)
  );
}

function extractRawRooms(snap) {
  const raw = [];
  snap.forEach((d) => {
    const data = d.data() || {};
    const updatedAtMs = (data.updatedAt && typeof data.updatedAt.toMillis === "function")
      ? data.updatedAt.toMillis()
      : ((data.createdAt && typeof data.createdAt.toMillis === "function")
          ? data.createdAt.toMillis()
          : 0);
    const roundStartAtMs = (data.roundStartAt && typeof data.roundStartAt.toMillis === "function")
      ? data.roundStartAt.toMillis()
      : 0;
    raw.push({
      ...data,
      roomCode: typeof data.roomCode === "string" && data.roomCode ? data.roomCode : d.id,
      updatedAtMs,
      roundStartAtMs
    });
  });
  return raw;
}

function mergeRawRooms(lobbyList, playingList) {
  const map = new Map();
  const add = (list) => {
    if (!Array.isArray(list)) return;
    for (let i = 0; i < list.length; i++) {
      const r = list[i];
      if (!r || !r.roomCode) continue;
      const prev = map.get(r.roomCode);
      if (!prev || (Number(r.updatedAtMs) || 0) >= (Number(prev.updatedAtMs) || 0)) {
        map.set(r.roomCode, r);
      }
    }
  };
  add(lobbyList);
  add(playingList);
  return Array.from(map.values());
}

async function hydrateOpenRooms(raw) {
  const filtered = sortAndFilterOpenRooms(raw, {
    nowMs: getServerNowMs(),
    myTzOffsetMin: new Date().getTimezoneOffset(),
    myUid: auth && auth.currentUser ? auth.currentUser.uid : "",
    maxAgeMs: OPEN_ROOM_MAX_AGE_MS,
    minPlayingLeftMs: MID_ROUND_MIN_LEFT_MS + 3000
  });
  const hostProfiles = await fetchProfilesByUids(filtered.map((r) => r.hostUid));
  return filtered.map((r) => {
    const prof = r.hostUid ? hostProfiles.get(r.hostUid) : null;
    return {
      ...r,
      hostName: sanitizeName((prof && prof.name) || "Host"),
      hostAvatarId: sanitizeAvatarId((prof && prof.avatarId) || "shiba_pup"),
      hostFlair: sanitizeFlair(prof && prof.flair)
    };
  });
}

async function fetchOpenRooms(maxRooms = 30) {
  const session = await ensureAnonymousSession();
  if (!session.ok || !auth || !auth.currentUser || !db) {
    return {
      ok: false,
      rooms: [],
      message: session.message || "Open rooms unavailable offline."
    };
  }
  const cap = clampInt(maxRooms, 1, 30, 30);
  try {
    const [lobbySnap, playingSnap] = await Promise.all([
      getDocs(buildOpenRoomsQuery("lobby", cap)),
      getDocs(buildOpenRoomsQuery("playing", cap)).catch((err) => {
        console.warn("Playing open rooms fetch skipped:", (err && err.code) || err);
        return null;
      })
    ]);
    const raw = mergeRawRooms(
      extractRawRooms(lobbySnap),
      playingSnap ? extractRawRooms(playingSnap) : []
    );
    const rooms = await hydrateOpenRooms(raw);
    return { ok: true, rooms };
  } catch (err) {
    console.warn("Open rooms fetch failed:", (err && err.code) || err);
    return {
      ok: false,
      rooms: [],
      message: "Could not load open rooms right now."
    };
  }
}

function subscribeOpenRooms(onUpdate, maxRooms = 30) {
  let cancelled = false;
  let unsubLobby = null;
  let unsubPlaying = null;
  let lobbyRaw = [];
  let playingRaw = [];
  let lobbyReady = false;
  let playingReady = false;
  let snapSeq = 0;
  const cap = clampInt(maxRooms, 1, 30, 30);
  const safeNotify = (payload) => {
    if (!cancelled && typeof onUpdate === "function") onUpdate(payload);
  };
  const pushMerged = async () => {
    const raw = mergeRawRooms(lobbyRaw, playingRaw);
    if (raw.length === 0 && !(lobbyReady && playingReady)) return;
    const seq = ++snapSeq;
    try {
      const rooms = await hydrateOpenRooms(raw);
      if (cancelled || seq !== snapSeq) return;
      if (rooms.length === 0 && !(lobbyReady && playingReady)) return;
      safeNotify({ ok: true, rooms, raw });
    } catch (err) {
      if (cancelled || seq !== snapSeq) return;
      console.warn("Open rooms hydrate failed:", (err && err.code) || err);
      safeNotify({ ok: false, rooms: [], message: "Could not load open rooms right now." });
    }
  };

  let fallbackTimer = null;
  (async () => {
    if (typeof navigator !== "undefined" && navigator.onLine === false) {
      safeNotify({ ok: false, rooms: [], message: "You appear offline — reconnect to see open rooms." });
      return;
    }
    const session = await ensureAnonymousSession();
    if (cancelled) return;
    if (!session.ok || !auth || !auth.currentUser || !db) {
      safeNotify({
        ok: false,
        rooms: [],
        message: session.message || "Open rooms unavailable offline."
      });
      return;
    }
    fallbackTimer = setTimeout(() => {
      fallbackTimer = null;
      if (!cancelled && (!lobbyReady || !playingReady)) {
        lobbyReady = true;
        playingReady = true;
        pushMerged();
      }
    }, 5000);
    unsubLobby = onSnapshot(
      buildOpenRoomsQuery("lobby", cap),
      (snap) => {
        if (cancelled) return;
        if (snap.empty && snap.metadata && snap.metadata.fromCache) return;
        lobbyReady = true;
        lobbyRaw = extractRawRooms(snap);
        pushMerged();
      },
      (err) => {
        if (cancelled) return;
        lobbyReady = true;
        console.warn("Open rooms stream error:", (err && err.code) || err);
        safeNotify({ ok: false, rooms: [], message: "Could not load open rooms right now." });
      }
    );
    unsubPlaying = onSnapshot(
      buildOpenRoomsQuery("playing", cap),
      (snap) => {
        if (cancelled) return;
        if (snap.empty && snap.metadata && snap.metadata.fromCache) return;
        playingReady = true;
        playingRaw = extractRawRooms(snap);
        pushMerged();
      },
      (err) => {
        if (cancelled) return;
        playingReady = true;
        console.warn("Playing open rooms stream skipped:", (err && err.code) || err);
        playingRaw = [];
        pushMerged();
      }
    );
  })();

  return () => {
    cancelled = true;
    if (fallbackTimer) {
      clearTimeout(fallbackTimer);
      fallbackTimer = null;
    }
    if (unsubLobby) {
      try { unsubLobby(); } catch (_) {}
      unsubLobby = null;
    }
    if (unsubPlaying) {
      try { unsubPlaying(); } catch (_) {}
      unsubPlaying = null;
    }
  };
}

async function saveCloudBackup({ clientUpdatedAtMs, payloadJson, summary } = {}) {
  if (typeof navigator !== "undefined" && navigator.onLine === false) {
    return { ok: false, offline: true };
  }
  if (typeof payloadJson !== "string" || payloadJson.length < 2 || payloadJson.length > 65536 || payloadJson[0] !== "{") {
    return { ok: false };
  }
  const session = await ensureAnonymousSession({ silent: true });
  if (!session || !session.ok || !db) return { ok: false, offline: true };
  const s = summary && typeof summary === "object" ? summary : {};
  try {
    await setDoc(doc(db, "saves", session.uid), {
      uid: session.uid,
      schemaVersion: 1,
      clientUpdatedAtMs: clampInt(clientUpdatedAtMs, 0, 4102444800000, Date.now()),
      payloadJson,
      summary: {
        name: sanitizeName(s.name),
        avatarId: sanitizeAvatarId(s.avatarId),
        roundsPlayed: clampInt(s.roundsPlayed, 0, 1000000, 0),
        achievementsUnlocked: clampInt(s.achievementsUnlocked, 0, 500, 0),
        dailyDays: clampInt(s.dailyDays, 0, 10000, 0),
        highScore: clampInt(s.highScore, 0, 99999, 0)
      },
      updatedAt: serverTimestamp()
    });
    return { ok: true, uid: session.uid };
  } catch (_) {
    return { ok: false };
  }
}

function sanitizePartyPrefs(raw = {}) {
  const src = raw && typeof raw === "object" ? raw : {};
  const g = typeof src.gridSize === "boolean" ? NaN : Number(src.gridSize);
  const ml = typeof src.minLen === "boolean" ? NaN : Number(src.minLen);
  const ts = typeof src.timerSec === "boolean" ? NaN : Number(src.timerSec);
  const pc = typeof src.playerCount === "boolean" ? NaN : Number(src.playerCount);
  const bs = typeof src.botSkill === "string" ? src.botSkill : "";
  return {
    gridSize: VALID_GRID_SIZES.includes(g) ? g : 4,
    minLen: VALID_MIN_LENS.includes(ml) ? ml : 3,
    timerSec: VALID_TIMER_SECS.includes(ts) ? ts : 90,
    playerCount: [1, 2, 3, 4].includes(pc) ? pc : 3,
    botSkill: VALID_BOT_SKILLS.includes(bs) ? bs : "sharp"
  };
}

async function fetchPartyPrefs({ timeoutMs = 800 } = {}) {
  if (typeof navigator !== "undefined" && navigator.onLine === false) {
    return { ok: false, offline: true, prefs: null };
  }
  const budgetMs = Math.max(100, Math.min(5000, Number(timeoutMs) || 800));
  let timer = null;
  try {
    const work = (async () => {
      const user = await waitForAuthReady(budgetMs);
      if (!user || !db) return { ok: true, prefs: null, noUser: true };
      const snap = await getDoc(doc(db, "partyPrefs", user.uid));
      if (!snap.exists()) return { ok: true, prefs: null };
      const data = snap.data() || {};
      return {
        ok: true,
        prefs: sanitizePartyPrefs(data),
        updatedAtMs: timestampMs(data.updatedAt)
      };
    })().catch(() => ({ ok: false, prefs: null }));
    const timeout = new Promise((resolve) => {
      timer = setTimeout(() => resolve({ ok: false, timedOut: true, prefs: null }), budgetMs);
    });
    return await Promise.race([work, timeout]);
  } catch (_) {
    return { ok: false, prefs: null };
  } finally {
    if (timer) clearTimeout(timer);
  }
}

async function savePartyPrefs(raw = {}) {
  if (typeof navigator !== "undefined" && navigator.onLine === false) {
    return { ok: false, offline: true };
  }
  const clean = sanitizePartyPrefs(raw);
  const session = await ensureAnonymousSession({ silent: true });
  if (!session || !session.ok || !db) return { ok: false, offline: true };
  try {
    await setDoc(doc(db, "partyPrefs", session.uid), {
      uid: session.uid,
      ...clean,
      updatedAt: serverTimestamp()
    });
    return { ok: true, uid: session.uid, prefs: clean };
  } catch (_) {
    return { ok: false };
  }
}

async function submitSuggestion({ text, name, appVersion } = {}) {
  if (typeof navigator !== "undefined" && navigator.onLine === false) {
    return { ok: false, offline: true, message: "You appear offline — reconnect to send." };
  }
  const cleanText = String(text || "").replace(/\r\n/g, "\n").trim().slice(0, 150);
  if (!cleanText) {
    return { ok: false, message: "Write a short suggestion first." };
  }
  const session = await ensureAnonymousSession();
  if (!session || !session.ok || !db) {
    return { ok: false, message: (session && session.message) || "Could not connect right now." };
  }
  const safeName = sanitizeName(name !== undefined ? name : getLocalAvatarProfile().name);
  const rawVer = String(appVersion || "").trim();
  const safeVer = /^v\d{1,5}$/.test(rawVer) ? rawVer : "v0";
  try {
    const batch = writeBatch(db);
    batch.set(doc(db, "suggestionThrottle", session.uid), {
      uid: session.uid,
      lastSentAt: serverTimestamp()
    });
    batch.set(doc(collection(db, "suggestions")), {
      uid: session.uid,
      name: safeName,
      text: cleanText,
      appVersion: safeVer,
      status: "new",
      createdAt: serverTimestamp()
    });
    await batch.commit();
    return { ok: true, uid: session.uid };
  } catch (err) {
    if (err && err.code === "permission-denied") {
      return { ok: false, message: "Please wait a minute before sending another suggestion." };
    }
    return { ok: false, message: "Couldn't send right now — please try again." };
  }
}

function timestampMs(ts) {
  return (ts && typeof ts.toMillis === "function") ? ts.toMillis() : 0;
}

function hasRoomStateChanged(prevRoom, nextRoom) {
  if (!prevRoom || !nextRoom) return prevRoom !== nextRoom;
  const prevMembers = Array.isArray(prevRoom.memberIds) ? prevRoom.memberIds.join(",") : "";
  const nextMembers = Array.isArray(nextRoom.memberIds) ? nextRoom.memberIds.join(",") : "";
  return prevRoom.status !== nextRoom.status
    || Number(prevRoom.boardNum || 0) !== Number(nextRoom.boardNum || 0)
    || prevRoom.roundSeed !== nextRoom.roundSeed
    || prevRoom.hostUid !== nextRoom.hostUid
    || Number(prevRoom.gridSize || 0) !== Number(nextRoom.gridSize || 0)
    || Number(prevRoom.minLen || 0) !== Number(nextRoom.minLen || 0)
    || Number(prevRoom.timerSec || 0) !== Number(nextRoom.timerSec || 0)
    || Number(prevRoom.botCount || 0) !== Number(nextRoom.botCount || 0)
    || prevRoom.botSkill !== nextRoom.botSkill
    || prevMembers !== nextMembers
    || timestampMs(prevRoom.roundStartAt) !== timestampMs(nextRoom.roundStartAt)
    || timestampMs(prevRoom.finishedAt) !== timestampMs(nextRoom.finishedAt)
    || timestampMs(prevRoom.updatedAt) !== timestampMs(nextRoom.updatedAt);
}

function buildPlayersSig(list) {
  if (!Array.isArray(list)) return "";
  return list
    .map((p) => {
      if (!p) return "";
      const uid = typeof p.uid === "string" ? p.uid : "";
      const subR = Number(p.submittedRound) || 0;
      const name = typeof p.name === "string" ? p.name : "";
      const avatarId = typeof p.avatarId === "string" ? p.avatarId : "";
      const flair = sanitizeFlair(p.flair);
      const reaction = typeof p.reaction === "string" ? p.reaction : "";
      const reactionRound = Number(p.reactionRound) || 0;
      return `${uid}:${subR}:${name}:${avatarId}:${flair}:${reaction}:${reactionRound}`;
    })
    .filter(Boolean)
    .sort()
    .join("|");
}

function buildPlayersFullSig(list) {
  if (!Array.isArray(list)) return "";
  return list
    .map((p) => {
      if (!p) return "";
      const uid = typeof p.uid === "string" ? p.uid : "";
      const roundNum = Number(p.roundNum) || 0;
      const liveScore = Number(p.liveScore) || 0;
      const liveWordCount = Number(p.liveWordCount) || 0;
      const subR = Number(p.submittedRound) || 0;
      const name = typeof p.name === "string" ? p.name : "";
      const avatarId = typeof p.avatarId === "string" ? p.avatarId : "";
      const flair = sanitizeFlair(p.flair);
      const reaction = typeof p.reaction === "string" ? p.reaction : "";
      const reactionRound = Number(p.reactionRound) || 0;
      const updatedMs = timestampMs(p.updatedAt);
      return `${uid}:${roundNum}:${liveScore}:${liveWordCount}:${subR}:${name}:${avatarId}:${flair}:${reaction}:${reactionRound}:${updatedMs}`;
    })
    .filter(Boolean)
    .sort()
    .join("|");
}

function isStartedRoundAdoptable(room, baselineBoardNum, expectedHostUid, attemptedSeeds = null, nowMs = getServerNowMs()) {
  if (!room || room.status !== "playing") return false;
  const bn = Number(room.boardNum) || 0;
  if (bn <= (Number(baselineBoardNum) || 0)) return false;
  if (expectedHostUid && room.hostUid !== expectedHostUid) return false;
  if (!room.roundSeed) return false;
  const startMs = timestampMs(room.roundStartAt);
  if (startMs <= 0) return false;
  const hasSeedMatch = !!(
    attemptedSeeds
    && ((typeof attemptedSeeds.has === "function" && attemptedSeeds.has(room.roundSeed))
      || (Array.isArray(attemptedSeeds) && attemptedSeeds.includes(room.roundSeed)))
  );
  if (hasSeedMatch) {
    const timerMs = (Number(room.timerSec) || 90) * 1000;
    const elapsed = nowMs - startMs;
    return elapsed < (timerMs + 1500);
  }
  return getPlayingRoomRemainingMs(room, nowMs) > 2000;
}

async function fetchSubmissionsNow(targetCode) {
  const code = targetCode || state.roomCode;
  if (!code || !state.room || state.roomCode !== code || !auth || !auth.currentUser || !db) {
    return false;
  }
  const curBoard = Number(state.room.boardNum) || 0;
  maybeAttachSubmissions(code);
  const myUid = auth.currentUser.uid;
  const myDoc = rawPlayers.find((p) => p && p.uid === myUid);
  const iSubmitted = !!(myDoc && Number(myDoc.submittedRound) === curBoard);
  const canListSubs = state.room.status !== "lobby" && curBoard >= 1 && (iSubmitted || isLocalSubmitWindowClosed(state.room));
  try {
    const [playersSnap, subsSnap] = await withRoomTimeout(
      Promise.all([
        getDocsFromServer(collection(db, "rooms", code, "players")).catch(() => null),
        canListSubs ? getDocsFromServer(collection(db, "rooms", code, "submissions")).catch(() => null) : Promise.resolve(null)
      ]),
      6000
    );
    if (state.roomCode !== code) return false;
    if (playersSnap) {
      const pList = [];
      playersSnap.forEach((d) => {
        const pd = d.data() || {};
        pList.push({ ...pd, uid: pd.uid || d.id });
      });
      rawPlayers = pList;
    }
    if (subsSnap) {
      const sList = [];
      subsSnap.forEach((d) => {
        const sd = d.data() || {};
        sList.push({ ...sd, uid: sd.uid || d.id });
      });
      rawSubmissions = sList;
    }
    maybeAttachSubmissions(code);
    rebuildActivePlayers();
    emit();
    return true;
  } catch (_) {
    return false;
  }
}

function refreshRoomState({
  includeSubmissions = false,
  reattachIfStale = true,
  forceReattach = false,
  recoverNetwork = false,
  forceTokenRefresh = false
} = {}) {
  if (!state.roomCode || !auth || !auth.currentUser || !db) {
    return Promise.resolve({ ok: false, skipped: true });
  }
  if (roomRefreshInFlight) {
    if (forceReattach) roomRefreshNeedsForceReattach = true;
    return roomRefreshInFlight;
  }
  const code = state.roomCode;
  const myUid = auth.currentUser.uid;
  const prevRoom = state.room;
  const prevPlayersSig = buildPlayersSig(rawPlayers);
  const promise = (async () => {
    let didRecover = false;
    try {
      if (recoverNetwork && activeRoomWrites === 0) {
        await recoverFirestoreConnection({ forceTokenRefresh }).catch(() => {});
        didRecover = true;
        if (state.roomCode !== code) return { ok: false, stale: true };
      }

      const fetchCore = () => withRoomTimeout(
        Promise.all([
          getDocFromServer(doc(db, "rooms", code)),
          getDocsFromServer(collection(db, "rooms", code, "players")).catch(() => null)
        ]),
        6500
      );

      let roomSnap;
      let playersSnap;
      try {
        [roomSnap, playersSnap] = await fetchCore();
      } catch (err) {
        const online = typeof navigator === "undefined" || navigator.onLine !== false;
        if (!recoverNetwork && online && activeRoomWrites === 0 && state.roomCode === code && isTransientRoomError(err)) {
          await recoverFirestoreConnection({ forceTokenRefresh: !!(err && err.code === "unauthenticated") }).catch(() => {});
          didRecover = true;
          if (state.roomCode !== code) return { ok: false, stale: true };
          [roomSnap, playersSnap] = await fetchCore();
        } else {
          throw err;
        }
      }

      if (state.roomCode !== code) return { ok: false, stale: true };
      if (!roomSnap.exists()) {
        detachRoomListeners();
        state.roomCode = "";
        state.room = null;
        state.players = [];
        state.lastError = "Room was closed.";
        emit();
        return { ok: false, gone: true };
      }
      const freshRoom = roomSnap.data();
      if (Array.isArray(freshRoom.memberIds) && !freshRoom.memberIds.includes(myUid)) {
        detachRoomListeners();
        state.roomCode = "";
        state.room = null;
        state.players = [];
        emit();
        return { ok: false, removed: true };
      }
      const roomChangedOnServer = hasRoomStateChanged(prevRoom, freshRoom);

      state.room = freshRoom;
      state.lastError = "";
      lastRoomSnapAt = Date.now();
      let playersChangedOnServer = false;
      if (playersSnap) {
        const pList = [];
        playersSnap.forEach((d) => {
          const pd = d.data() || {};
          pList.push({ ...pd, uid: pd.uid || d.id });
        });
        playersChangedOnServer = buildPlayersSig(pList) !== prevPlayersSig;
        rawPlayers = pList;
      }

      const curBoard = Number(freshRoom.boardNum) || 0;
      const myDoc = rawPlayers.find((p) => p && p.uid === myUid);
      const iSubmitted = !!(myDoc && Number(myDoc.submittedRound) === curBoard);
      if (
        freshRoom.status !== "lobby"
        && curBoard >= 1
        && (includeSubmissions || iSubmitted || isLocalSubmitWindowClosed(freshRoom))
      ) {
        const subsSnap = await withRoomTimeout(
          getDocsFromServer(collection(db, "rooms", code, "submissions")),
          5000
        ).catch(() => null);
        if (state.roomCode !== code) return { ok: false, stale: true };
        if (subsSnap) {
          const sList = [];
          subsSnap.forEach((d) => {
            const sd = d.data() || {};
            sList.push({ ...sd, uid: sd.uid || d.id });
          });
          rawSubmissions = sList;
        }
      }

      if (!startRoundInFlight) maybeAttachSubmissions(code);
      rebuildActivePlayers();
      emit();

      const now = Date.now();
      const streamNeverAcked = lastStreamReattachAt > 0
        && lastStreamSnapAt < lastStreamReattachAt
        && (now - lastStreamReattachAt) > 10000;
      const streamQuietTooLong = lastStreamSnapAt > 0
        && (now - lastStreamSnapAt) > STREAM_QUIET_REATTACH_MS
        && (now - lastStreamReattachAt) > STREAM_QUIET_REATTACH_MS;
      const missedRoomPush = roomChangedOnServer && (!lastStreamSnapAt || (now - lastStreamSnapAt) > 3500);
      const missedPlayersPush = playersChangedOnServer && (!lastPlayersStreamSnapAt || (now - lastPlayersStreamSnapAt) > 3500);
      const wantForce = forceReattach || didRecover || roomRefreshNeedsForceReattach;
      let reattached = false;
      if (activeRoomWrites === 0) {
        roomRefreshNeedsForceReattach = false;
        if (
          state.roomCode === code
          && (wantForce || (reattachIfStale && (now - lastStreamReattachAt) > 3000 && (missedRoomPush || missedPlayersPush || streamNeverAcked || streamQuietTooLong)))
        ) {
          if (streamNeverAcked && !didRecover && !recoverNetwork && activeRoomWrites === 0) {
            await recoverFirestoreConnection().catch(() => {});
          }
          if (activeRoomWrites === 0 && state.roomCode === code) {
            attachRoomListeners(code, { preserveClockSync: true, preserveData: true });
            reattached = true;
          }
        }
      }
      return { ok: true, changed: roomChangedOnServer || playersChangedOnServer, reattached };
    } catch (err) {
      roomRefreshNeedsForceReattach = false;
      return { ok: false, error: (err && err.code) || "error" };
    } finally {
      if (roomRefreshInFlight === promise) roomRefreshInFlight = null;
    }
  })();
  roomRefreshInFlight = promise;
  return promise;
}

window.LiveParty = {
  subscribe,
  getState,
  parseRoomInput,
  isValidDateKey,
  getShareUrl,
  getServerNowMs,
  getPlayingRoomRemainingMs,
  isStartedRoundAdoptable,
  hasSignedInUser,
  ensureSession: ensureAnonymousSession,
  createRoom,
  joinRoom,
  leaveRoom,
  updateRoomSettings,
  updateMyProfile,
  startRound,
  resetMyRoundDoc,
  pushLiveScore,
  sendReaction,
  submitFinalWords,
  ensureSubmissionsLoaded: () => fetchSubmissionsNow(state.roomCode),
  refreshRoomState,
  getLastRoomSnapAt: () => lastRoomSnapAt,
  getLastStreamSnapAt: () => Math.max(lastStreamSnapAt, lastPlayersStreamSnapAt),
  getLastRoomStreamSnapAt: () => lastStreamSnapAt,
  getLastStartError: () => lastStartError,
  isSubmitWindowClosed: () => isLocalSubmitWindowClosed(state.room),
  getSubmitWindowRemainingMs: () => getSubmitWindowRemainingMs(state.room),
  finishRoomRound,
  returnToRoomLobby,
  sortAndFilterOpenRooms,
  fetchOpenRooms,
  subscribeOpenRooms,
  rankDailyEntries,
  resolveDailyEntriesWithProfiles,
  submitDailyScore,
  fetchDailyLeaderboard,
  checkFinalizedDailyWinner,
  saveCloudBackup,
  fetchPartyPrefs,
  savePartyPrefs,
  submitSuggestion
};
try { window.dispatchEvent(new Event("poggle:liveparty-ready")); } catch (_) {}

const authReadyResolvers = [];

function resolveAuthReady(user) {
  while (authReadyResolvers.length > 0) {
    const fn = authReadyResolvers.shift();
    try { fn(user || null); } catch (_) {}
  }
}

function waitForAuthReady(timeoutMs = 800) {
  if (state.ready) {
    return Promise.resolve(auth && auth.currentUser ? auth.currentUser : null);
  }
  return new Promise((resolve) => {
    let done = false;
    let timer = null;
    const finish = (user) => {
      if (done) return;
      done = true;
      if (timer) clearTimeout(timer);
      const idx = authReadyResolvers.indexOf(finish);
      if (idx >= 0) authReadyResolvers.splice(idx, 1);
      resolve(user || null);
    };
    authReadyResolvers.push(finish);
    timer = setTimeout(() => finish(null), Math.max(50, Number(timeoutMs) || 800));
  });
}

const FIREBASE_CONFIG = {
  apiKey: "AIzaSyBISN4EFhiAv3P4W1aCpC1x4iAfCzd3bpU",
  authDomain: "gen-lang-client-0166983286.firebaseapp.com",
  projectId: "gen-lang-client-0166983286",
  storageBucket: "gen-lang-client-0166983286.firebasestorage.app",
  messagingSenderId: "434223566335",
  appId: "1:434223566335:web:3558cbd64cc5aef72d6bca",
  firestoreDatabaseId: "(default)"
};

async function init() {
  try {
    app = initializeApp(FIREBASE_CONFIG);
    const dbId = FIREBASE_CONFIG.firestoreDatabaseId || "(default)";
    try {
      db = initializeFirestore(app, { experimentalAutoDetectLongPolling: true }, dbId);
    } catch (_) {
      db = getFirestore(app, dbId);
    }
    auth = getAuth(app);

    onAuthStateChanged(auth, (user) => {
      if (user) {
        state.user = { uid: user.uid };
        upsertMyProfile(getLocalAvatarProfile()).catch(() => {});
        if (window.CloudBackup && typeof window.CloudBackup.onAuthReady === "function") {
          window.CloudBackup.onAuthReady();
        }
        if (window.PartyPrefsStore && typeof window.PartyPrefsStore.onAuthReady === "function") {
          window.PartyPrefsStore.onAuthReady(user);
        }
      } else {
        detachRoomListeners();
        state.user = null;
        state.roomCode = "";
        state.room = null;
        state.players = [];
      }
      state.ready = true;
      resolveAuthReady(user);
      emit();
    });
  } catch (err) {
    state.initError = err instanceof Error ? err.message : String(err);
    state.ready = true;
    resolveAuthReady(null);
    emit();
  }
}

initPromise = init();
