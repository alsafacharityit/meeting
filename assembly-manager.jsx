import { useState, useEffect, useCallback, useMemo, useRef } from "react";
import Papa from "papaparse";
import {
  Users, Calendar, ScanLine, FileText, Plus, Search, Check, X, Send, Clock,
  Home, Trash2, CheckCircle, Hash, Phone, User, LogIn, ArrowRight, ChevronLeft,
  Eye, EyeOff, CircleDot, BarChart3, AlertTriangle, Shield, Upload, FileSpreadsheet,
  Camera, QrCode, Copy, Smartphone, XCircle, Lock, LogOut, MessageSquare, Edit3,
  ChevronDown, PlayCircle, StopCircle, Loader2
} from "lucide-react";

/* ══════════════════ QR CODE GENERATOR ══════════════════ */
const QR = (() => {
  const EXP = new Uint8Array(256), LOG = new Uint8Array(256);
  let v = 1;
  for (let i = 0; i < 255; i++) { EXP[i] = v; LOG[v] = i; v *= 2; if (v >= 256) v ^= 0x11d; }
  EXP[255] = EXP[0];
  function gfMul(a, b) { return a === 0 || b === 0 ? 0 : EXP[(LOG[a] + LOG[b]) % 255]; }
  function rsEncode(data, ecLen) {
    let gen = [1];
    for (let i = 0; i < ecLen; i++) { const n = new Array(gen.length + 1).fill(0); for (let j = 0; j < gen.length; j++) { n[j] ^= gen[j]; n[j + 1] ^= gfMul(gen[j], EXP[i]); } gen = n; }
    const msg = new Uint8Array(data.length + ecLen); msg.set(data);
    for (let i = 0; i < data.length; i++) { const c = msg[i]; if (c) for (let j = 0; j < gen.length; j++) msg[i + j] ^= gfMul(gen[j], c); }
    return Array.from(msg.slice(data.length));
  }
  const AL = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./:";
  function encode(text) {
    text = text.toUpperCase().slice(0, 20); const S = 25;
    const m = Array.from({ length: S }, () => new Uint8Array(S));
    const res = Array.from({ length: S }, () => new Uint8Array(S));
    function finder(r, c) { for (let dr = -1; dr <= 7; dr++) for (let dc = -1; dc <= 7; dc++) { const rr = r + dr, cc = c + dc; if (rr < 0 || rr >= S || cc < 0 || cc >= S) continue; res[rr][cc] = 1; m[rr][cc] = (dr === -1 || dr === 7 || dc === -1 || dc === 7) ? 0 : (dr === 0 || dr === 6 || dc === 0 || dc === 6) ? 1 : (dr >= 2 && dr <= 4 && dc >= 2 && dc <= 4) ? 1 : 0; } }
    finder(0, 0); finder(0, S - 7); finder(S - 7, 0);
    for (let dr = -2; dr <= 2; dr++) for (let dc = -2; dc <= 2; dc++) { res[18 + dr][18 + dc] = 1; m[18 + dr][18 + dc] = (Math.abs(dr) === 2 || Math.abs(dc) === 2 || (dr === 0 && dc === 0)) ? 1 : 0; }
    for (let i = 8; i < S - 8; i++) { res[6][i] = res[i][6] = 1; m[6][i] = m[i][6] = i % 2 === 0 ? 1 : 0; }
    res[S - 8][8] = 1; m[S - 8][8] = 1;
    for (let i = 0; i < 9; i++) { if (i < S) { res[8][i] = res[i][8] = 1; } }
    for (let i = 0; i < 8; i++) { res[8][S - 1 - i] = res[S - 1 - i][8] = 1; }
    const bits = [0, 0, 1, 0]; const len = text.length;
    for (let i = 8; i >= 0; i--) bits.push((len >> i) & 1);
    for (let i = 0; i < len; i += 2) { const a = AL.indexOf(text[i]); if (i + 1 < len) { let val = a * 45 + AL.indexOf(text[i + 1]); for (let j = 10; j >= 0; j--) bits.push((val >> j) & 1); } else { for (let j = 5; j >= 0; j--) bits.push((a >> j) & 1); } }
    const cap = 128; while (bits.length < cap) bits.push(0); bits.length = Math.min(bits.length, cap);
    while (bits.length % 8) bits.push(0);
    const pads = [0xEC, 0x11]; let pi = 0; while (bits.length < cap) { const w = pads[pi++ % 2]; for (let j = 7; j >= 0; j--) bits.push((w >> j) & 1); }
    const db = []; for (let i = 0; i < bits.length; i += 8) { let b = 0; for (let j = 0; j < 8; j++) b = (b << 1) | (bits[i + j] || 0); db.push(b); }
    const ec = rsEncode(new Uint8Array(db), 16); const all = []; [...db, ...ec].forEach(b => { for (let j = 7; j >= 0; j--) all.push((b >> j) & 1); });
    let bi = 0, up = true;
    for (let col = S - 1; col >= 0; col -= 2) { if (col === 6) col = 5; const rows = up ? Array.from({ length: S }, (_, i) => S - 1 - i) : Array.from({ length: S }, (_, i) => i); for (const row of rows) for (let dc = 0; dc <= 1; dc++) { const c = col - dc; if (c < 0 || res[row][c]) continue; if (bi < all.length) m[row][c] = all[bi++]; } up = !up; }
    for (let r = 0; r < S; r++) for (let c = 0; c < S; c++) if (!res[r][c] && (r + c) % 2 === 0) m[r][c] ^= 1;
    const fmt = [1,0,1,0,1,0,0,0,0,0,1,0,0,1,0];
    const f1 = [[8,0],[8,1],[8,2],[8,3],[8,4],[8,5],[8,7],[8,8],[7,8],[5,8],[4,8],[3,8],[2,8],[1,8],[0,8]];
    const f2 = [[S-1,8],[S-2,8],[S-3,8],[S-4,8],[S-5,8],[S-6,8],[S-7,8],[8,S-8],[8,S-7],[8,S-6],[8,S-5],[8,S-4],[8,S-3],[8,S-2],[8,S-1]];
    for (let i = 0; i < 15; i++) { m[f1[i][0]][f1[i][1]] = fmt[i]; m[f2[i][0]][f2[i][1]] = fmt[i]; }
    return m;
  }
  return { encode };
})();

function QRCodeSVG({ data, size = 140 }) {
  const matrix = useMemo(() => { try { return QR.encode(data); } catch { const s = 25, m = Array.from({ length: s }, () => new Uint8Array(s)); let h = 0; for (let i = 0; i < data.length; i++) h = ((h << 5) - h + data.charCodeAt(i)) | 0; for (let r = 0; r < s; r++) for (let c = 0; c < s; c++) { h = ((h * 16807) % 2147483647); m[r][c] = Math.abs(h) % 3 === 0 ? 1 : 0; } return m; } }, [data]);
  const cells = matrix.length, cs = size / (cells + 2);
  return (<svg width={size} height={size} viewBox={`0 0 ${size} ${size}`}><rect width={size} height={size} fill="#fff" rx="4" />{matrix.map((row, r) => row.map((cell, c) => cell ? <rect key={`${r}-${c}`} x={(c+1)*cs} y={(r+1)*cs} width={cs+.5} height={cs+.5} fill="#1a1a2e" /> : null))}</svg>);
}

/* ══════════════════ HELPERS ══════════════════ */
function genCode() { const c = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"; let o = ""; for (let i = 0; i < 8; i++) o += c[Math.floor(Math.random() * c.length)]; return o; }
function fmtDate(d) { try { return new Date(d).toLocaleDateString("ar-SA", { year: "numeric", month: "long", day: "numeric" }); } catch { return d; } }
function fmtTime(d) { try { return new Date(d).toLocaleTimeString("ar-SA", { hour: "2-digit", minute: "2-digit" }); } catch { return d; } }

/* ══════════════════ AUTH CONFIG ══════════════════ */
const USERS = {
  admin: { password: "admin2026", role: "admin", label: "الأدمن" },
  gate1: { password: "gate1pass", role: "gate", label: "بوابة 1" },
  gate2: { password: "gate2pass", role: "gate", label: "بوابة 2" },
  gate3: { password: "gate3pass", role: "gate", label: "بوابة 3" },
};
const GATE_CODE = "GATE-2026";

/* ══════════════════ UI COMPONENTS ══════════════════ */
function Modal({ open, onClose, title, children, wide }) {
  if (!open) return null;
  return (<div className="fixed inset-0 z-50 flex items-center justify-center p-4" onClick={onClose}><div className="absolute inset-0 bg-black/40 backdrop-blur-sm" /><div className={`relative bg-white rounded-2xl shadow-2xl w-full ${wide ? "max-w-3xl" : "max-w-lg"} max-h-[90vh] overflow-hidden`} onClick={e => e.stopPropagation()}><div className="flex items-center justify-between p-5 border-b border-gray-100"><h3 className="text-lg font-bold text-gray-800">{title}</h3><button onClick={onClose} className="w-8 h-8 rounded-lg flex items-center justify-center hover:bg-gray-100 text-gray-400"><X size={18} /></button></div><div className="p-5 overflow-y-auto max-h-[calc(90vh-80px)]">{children}</div></div></div>);
}
function Input({ label, icon: Icon, ...props }) {
  return (<div className="mb-4">{label && <label className="block text-sm font-medium text-gray-600 mb-1.5">{label}</label>}<div className="relative">{Icon && <div className="absolute right-3 top-1/2 -translate-y-1/2 text-gray-400"><Icon size={16} /></div>}<input className={`w-full px-4 py-2.5 rounded-xl border border-gray-200 text-gray-800 bg-gray-50 focus:bg-white focus:border-teal-400 focus:ring-2 focus:ring-teal-100 outline-none transition text-sm ${Icon ? "pr-10" : ""}`} {...props} /></div></div>);
}
function Badge({ children, color = "gray" }) {
  const c = { green: "bg-emerald-50 text-emerald-700 border-emerald-200", red: "bg-red-50 text-red-600 border-red-200", yellow: "bg-amber-50 text-amber-700 border-amber-200", blue: "bg-blue-50 text-blue-700 border-blue-200", gray: "bg-gray-50 text-gray-600 border-gray-200", teal: "bg-teal-50 text-teal-700 border-teal-200" };
  return <span className={`inline-flex items-center px-2.5 py-0.5 rounded-full text-xs font-medium border ${c[color]}`}>{children}</span>;
}
function Toast({ message, type = "success", onClose }) {
  useEffect(() => { const t = setTimeout(onClose, 3500); return () => clearTimeout(t); }, [onClose]);
  return (<div className={`fixed top-4 left-1/2 -translate-x-1/2 z-[100] px-5 py-3 rounded-xl shadow-lg flex items-center gap-2 text-sm font-medium ${type === "success" ? "bg-emerald-600 text-white" : type === "error" ? "bg-red-600 text-white" : "bg-amber-500 text-white"}`}>{type === "success" ? <CheckCircle size={16} /> : <AlertTriangle size={16} />}{message}</div>);
}
function Btn({ children, color = "teal", className = "", ...props }) {
  const colors = { teal: "bg-teal-600 hover:bg-teal-700 text-white", amber: "bg-amber-500 hover:bg-amber-600 text-white", red: "bg-red-500 hover:bg-red-600 text-white", gray: "bg-gray-100 hover:bg-gray-200 text-gray-700", white: "bg-white hover:bg-gray-50 text-gray-700 border border-gray-200" };
  return <button className={`px-4 py-2.5 rounded-xl text-sm font-medium transition flex items-center justify-center gap-2 ${colors[color]} ${className}`} {...props}>{children}</button>;
}
function StatCard({ icon: Icon, label, value, color, sub }) {
  return (<div className="bg-white rounded-2xl p-5 shadow-sm border border-gray-100" style={{ borderRight: `4px solid ${color}` }}><div className="flex items-center justify-between mb-3"><div className="w-10 h-10 rounded-xl flex items-center justify-center" style={{ background: `${color}15` }}><Icon size={20} style={{ color }} /></div><span className="text-3xl font-bold text-gray-800">{value}</span></div><p className="text-sm text-gray-500">{label}</p>{sub && <p className="text-xs mt-1" style={{ color }}>{sub}</p>}</div>);
}

/* ══════════════════ LOGIN SCREEN ══════════════════ */
function LoginScreen({ onLogin }) {
  const [mode, setMode] = useState("account"); // account | gate_code
  const [username, setUsername] = useState("");
  const [password, setPassword] = useState("");
  const [gateCode, setGateCode] = useState("");
  const [error, setError] = useState("");
  const [showPw, setShowPw] = useState(false);

  const handleLogin = () => {
    setError("");
    if (mode === "account") {
      const user = USERS[username.toLowerCase()];
      if (!user || user.password !== password) { setError("اسم المستخدم أو كلمة المرور غير صحيحة"); return; }
      onLogin({ username: username.toLowerCase(), ...user });
    } else {
      if (gateCode.toUpperCase() !== GATE_CODE) { setError("رمز البوابة غير صحيح"); return; }
      onLogin({ username: "gate_shared", role: "gate", label: "بوابة (رمز مشترك)" });
    }
  };

  return (
    <div dir="rtl" className="min-h-screen bg-gradient-to-br from-[#0a3535] via-[#0f4c4c] to-[#134e4e] flex items-center justify-center p-4" style={{ fontFamily: "Tahoma, 'Segoe UI', sans-serif" }}>
      <div className="w-full max-w-sm">
        <div className="text-center mb-8">
          <div className="w-16 h-16 mx-auto rounded-2xl bg-white/10 backdrop-blur flex items-center justify-center mb-4"><Shield size={32} className="text-amber-400" /></div>
          <h1 className="text-2xl font-bold text-white">جمعية الصفا الخيرية</h1>
          <p className="text-teal-300 text-sm mt-1">نظام إدارة الجمعية العمومية</p>
        </div>

        <div className="bg-white rounded-2xl shadow-2xl p-6">
          {/* Mode Tabs */}
          <div className="flex gap-1 bg-gray-100 rounded-xl p-1 mb-5">
            <button onClick={() => { setMode("account"); setError(""); }} className={`flex-1 py-2 rounded-lg text-sm font-medium transition flex items-center justify-center gap-1.5 ${mode === "account" ? "bg-white text-gray-800 shadow-sm" : "text-gray-500"}`}><User size={14} /> حساب</button>
            <button onClick={() => { setMode("gate_code"); setError(""); }} className={`flex-1 py-2 rounded-lg text-sm font-medium transition flex items-center justify-center gap-1.5 ${mode === "gate_code" ? "bg-white text-gray-800 shadow-sm" : "text-gray-500"}`}><QrCode size={14} /> رمز بوابة</button>
          </div>

          {mode === "account" ? (
            <>
              <Input label="اسم المستخدم" icon={User} value={username} onChange={e => setUsername(e.target.value)} placeholder="admin أو gate1, gate2, gate3" onKeyDown={e => e.key === "Enter" && handleLogin()} />
              <div className="mb-4">
                <label className="block text-sm font-medium text-gray-600 mb-1.5">كلمة المرور</label>
                <div className="relative">
                  <div className="absolute right-3 top-1/2 -translate-y-1/2 text-gray-400"><Lock size={16} /></div>
                  <input type={showPw ? "text" : "password"} value={password} onChange={e => setPassword(e.target.value)} placeholder="••••••••" onKeyDown={e => e.key === "Enter" && handleLogin()}
                    className="w-full px-4 py-2.5 rounded-xl border border-gray-200 text-gray-800 bg-gray-50 focus:bg-white focus:border-teal-400 focus:ring-2 focus:ring-teal-100 outline-none transition text-sm pr-10 pl-10" />
                  <button onClick={() => setShowPw(!showPw)} className="absolute left-3 top-1/2 -translate-y-1/2 text-gray-400 hover:text-gray-600">{showPw ? <EyeOff size={16} /> : <Eye size={16} />}</button>
                </div>
              </div>
            </>
          ) : (
            <Input label="رمز البوابة" icon={QrCode} value={gateCode} onChange={e => setGateCode(e.target.value.toUpperCase())} placeholder="GATE-XXXX" dir="ltr" onKeyDown={e => e.key === "Enter" && handleLogin()} />
          )}

          {error && <div className="bg-red-50 text-red-600 text-xs rounded-lg p-3 mb-4 flex items-center gap-2"><AlertTriangle size={14} /> {error}</div>}

          <Btn onClick={handleLogin} className="w-full"><LogIn size={16} /> دخول</Btn>

          <div className="mt-4 bg-gray-50 rounded-xl p-3">
            <p className="text-[10px] text-gray-400 text-center">
              {mode === "account" ? "الأدمن: admin | البوابات: gate1, gate2, gate3" : `رمز البوابة المشترك: ${GATE_CODE}`}
            </p>
          </div>
        </div>
      </div>
    </div>
  );
}

/* ══════════════════ MAIN APP ══════════════════ */
export default function App() {
  const [auth, setAuth] = useState(null);
  const [page, setPage] = useState("dashboard");
  const [meetings, setMeetings] = useState([]);
  const [toast, setToast] = useState(null);
  const [sidebarOpen, setSidebarOpen] = useState(true);

  useEffect(() => {
    (async () => { try { const s = await window.storage.get("asm_v3"); if (s) { const d = JSON.parse(s.value); setMeetings(d.meetings || []); } } catch {} })();
  }, []);

  const save = useCallback(async (mt) => {
    try { await window.storage.set("asm_v3", JSON.stringify({ meetings: mt })); } catch {}
  }, []);

  const showToast = (msg, type = "success") => setToast({ message: msg, type });

  /* ── Meeting Operations ── */
  const createMeeting = (meeting) => {
    const nm = { ...meeting, id: `mt${Date.now()}`, status: "draft", members: [], invitations: {}, votes: {}, createdAt: new Date().toISOString() };
    const u = [...meetings, nm]; setMeetings(u); save(u); showToast("تم إنشاء الاجتماع"); return nm;
  };

  const updateMeeting = (id, updates) => {
    const u = meetings.map(m => m.id === id ? { ...m, ...updates } : m);
    setMeetings(u); save(u);
  };

  const uploadMembers = (meetingId, memberList) => {
    const meeting = meetings.find(m => m.id === meetingId);
    if (!meeting) return;
    const existing = new Set((meeting.members || []).map(m => m.phone));
    const toAdd = []; let skip = 0;
    memberList.forEach((m, i) => {
      if (!m.name || !m.phone) return;
      const ph = m.phone.replace(/\D/g, "");
      if (existing.has(ph)) { skip++; return; }
      existing.add(ph);
      toAdd.push({ id: `mb${Date.now()}_${i}`, name: m.name.trim(), phone: ph, nationalId: m.nationalId || "", memberNo: m.memberNo || String((meeting.members?.length || 0) + i + 1).padStart(4, "0") });
    });
    if (!toAdd.length) { showToast("لا يوجد أعضاء جدد", "warning"); return; }
    // Generate invitation codes
    const newInvs = { ...(meeting.invitations || {}) };
    toAdd.forEach(mb => { const code = genCode(); newInvs[code] = { memberId: mb.id, code, scanned: false, scannedAt: null, sentAt: null }; });
    const u = meetings.map(m => m.id === meetingId ? { ...m, members: [...(m.members || []), ...toAdd], invitations: newInvs } : m);
    setMeetings(u); save(u);
    showToast(`تم إضافة ${toAdd.length} عضو وتوليد دعواتهم${skip ? ` (${skip} مكرر)` : ""}`);
  };

  const sendInvitations = (meetingId) => {
    const meeting = meetings.find(m => m.id === meetingId);
    if (!meeting) return;
    const invs = { ...(meeting.invitations || {}) };
    let count = 0;
    Object.keys(invs).forEach(code => { if (!invs[code].sentAt) { invs[code] = { ...invs[code], sentAt: new Date().toISOString() }; count++; } });
    const u = meetings.map(m => m.id === meetingId ? { ...m, invitations: invs, status: m.status === "draft" ? "invited" : m.status } : m);
    setMeetings(u); save(u);
    showToast(`تم إرسال ${count} دعوة بنجاح`);
  };

  const startMeeting = (id) => { updateMeeting(id, { status: "active", startedAt: new Date().toISOString() }); showToast("تم بدء الاجتماع"); };
  const endMeeting = (id) => { updateMeeting(id, { status: "ended", endedAt: new Date().toISOString() }); showToast("تم إنهاء الاجتماع"); };

  const checkIn = (meetingId, code) => {
    const meeting = meetings.find(m => m.id === meetingId);
    if (!meeting || meeting.status !== "active") return { success: false, message: "الاجتماع غير نشط" };
    const inv = meeting.invitations?.[code.toUpperCase()];
    if (!inv) return { success: false, message: "رمز الدعوة غير صحيح" };
    if (inv.scanned) return { success: false, message: "تم تسجيل الحضور مسبقاً" };
    const member = meeting.members?.find(m => m.id === inv.memberId);
    const newInvs = { ...meeting.invitations, [code.toUpperCase()]: { ...inv, scanned: true, scannedAt: new Date().toISOString() } };
    const u = meetings.map(m => m.id === meetingId ? { ...m, invitations: newInvs } : m);
    setMeetings(u); save(u);
    return { success: true, message: `تم تسجيل حضور ${member?.name}`, member };
  };

  const createVote = (meetingId, vote) => {
    const meeting = meetings.find(m => m.id === meetingId);
    if (!meeting) return;
    const voteId = `v${Date.now()}`;
    const newVote = { ...vote, id: voteId, status: "active", results: {}, voters: [], createdAt: new Date().toISOString() };
    vote.options.forEach(o => { newVote.results[o] = 0; });
    const u = meetings.map(m => m.id === meetingId ? { ...m, votes: { ...(m.votes || {}), [voteId]: newVote } } : m);
    setMeetings(u); save(u); showToast("تم إنشاء التصويت");
  };

  const castVote = (meetingId, voteId, option, memberId) => {
    const meeting = meetings.find(m => m.id === meetingId);
    const vote = meeting?.votes?.[voteId];
    if (!vote || vote.status !== "active") return;
    if (vote.voters?.includes(memberId)) { showToast("تم التصويت مسبقاً", "warning"); return; }
    const uVote = { ...vote, results: { ...vote.results, [option]: (vote.results[option] || 0) + 1 }, voters: [...(vote.voters || []), memberId] };
    const u = meetings.map(m => m.id === meetingId ? { ...m, votes: { ...m.votes, [voteId]: uVote } } : m);
    setMeetings(u); save(u); showToast("تم تسجيل التصويت");
  };

  const closeVote = (meetingId, voteId) => {
    const meeting = meetings.find(m => m.id === meetingId);
    const vote = meeting?.votes?.[voteId];
    if (!vote) return;
    const u = meetings.map(m => m.id === meetingId ? { ...m, votes: { ...m.votes, [voteId]: { ...vote, status: "closed", closedAt: new Date().toISOString() } } } : m);
    setMeetings(u); save(u); showToast("تم إغلاق التصويت");
  };

  const activeMeeting = meetings.find(m => m.status === "active");

  if (!auth) return <LoginScreen onLogin={setAuth} />;

  /* ══════════ GATE VIEW ══════════ */
  if (auth.role === "gate") {
    return (
      <div dir="rtl" className="min-h-screen bg-gray-50" style={{ fontFamily: "Tahoma, 'Segoe UI', sans-serif" }}>
        {toast && <Toast message={toast.message} type={toast.type} onClose={() => setToast(null)} />}
        <header className="bg-gradient-to-l from-[#0f4c4c] to-[#0a3535] text-white px-5 py-4 flex items-center justify-between">
          <div className="flex items-center gap-3"><Shield size={22} className="text-amber-400" /><div><h1 className="font-bold text-sm">جمعية الصفا — تسجيل الحضور</h1><p className="text-teal-300 text-xs">{auth.label}</p></div></div>
          <button onClick={() => setAuth(null)} className="text-teal-300 hover:text-white text-xs flex items-center gap-1"><LogOut size={14} /> خروج</button>
        </header>
        <div className="p-4">
          <GateCheckIn activeMeeting={activeMeeting} checkIn={checkIn} showToast={showToast} />
        </div>
      </div>
    );
  }

  /* ══════════ ADMIN VIEW ══════════ */
  const nav = [
    { id: "dashboard", label: "الرئيسية", icon: Home },
    { id: "meetings", label: "الاجتماعات", icon: Calendar },
    { id: "checkin", label: "تسجيل الحضور", icon: ScanLine },
    { id: "voting", label: "التصويت", icon: CircleDot },
    { id: "reports", label: "التقارير", icon: FileText },
  ];

  const p = { meetings, activeMeeting, createMeeting, updateMeeting, uploadMembers, sendInvitations, startMeeting, endMeeting, checkIn, createVote, castVote, closeVote, showToast, setPage };

  return (
    <div dir="rtl" className="min-h-screen bg-gray-50 flex" style={{ fontFamily: "Tahoma, 'Segoe UI', sans-serif" }}>
      {toast && <Toast message={toast.message} type={toast.type} onClose={() => setToast(null)} />}
      {/* Sidebar */}
      <aside className={`fixed md:static z-40 h-screen transition-all duration-300 ${sidebarOpen ? "w-56" : "w-0 md:w-16"} bg-gradient-to-b from-[#0f4c4c] to-[#0a3535] text-white overflow-hidden flex-shrink-0`}>
        <div className="p-4 border-b border-white/10"><div className="flex items-center gap-2"><div className="w-9 h-9 rounded-xl bg-amber-500/20 flex items-center justify-center flex-shrink-0"><Shield size={18} className="text-amber-400" /></div>{sidebarOpen && <div className="min-w-0"><h1 className="text-sm font-bold truncate">جمعية الصفا</h1><p className="text-[10px] text-teal-300">الجمعية العمومية</p></div>}</div></div>
        <nav className="p-2 mt-2 space-y-1">{nav.map(item => (<button key={item.id} onClick={() => { setPage(item.id); if (window.innerWidth < 768) setSidebarOpen(false); }} className={`w-full flex items-center gap-3 px-3 py-2.5 rounded-xl text-sm transition-all ${page === item.id ? "bg-white/15 text-white font-medium" : "text-teal-200 hover:bg-white/10"}`}><item.icon size={18} className="flex-shrink-0" />{sidebarOpen && <span className="truncate">{item.label}</span>}</button>))}</nav>
        {sidebarOpen && <div className="absolute bottom-4 right-4 left-4"><button onClick={() => setAuth(null)} className="w-full bg-white/10 text-teal-200 hover:bg-white/15 rounded-xl px-3 py-2.5 text-xs flex items-center justify-center gap-2 transition"><LogOut size={14} /> تسجيل الخروج</button></div>}
      </aside>
      <main className="flex-1 min-w-0">
        <header className="bg-white border-b border-gray-100 px-4 md:px-6 py-3 flex items-center justify-between sticky top-0 z-30">
          <div className="flex items-center gap-3"><button onClick={() => setSidebarOpen(!sidebarOpen)} className="w-9 h-9 rounded-lg flex items-center justify-center hover:bg-gray-100 text-gray-500">{sidebarOpen ? <ChevronLeft size={18} /> : <ArrowRight size={18} />}</button><h2 className="text-lg font-bold text-gray-800">{nav.find(n => n.id === page)?.label}</h2></div>
          <div className="flex items-center gap-3">{activeMeeting && <Badge color="green"><span className="w-1.5 h-1.5 rounded-full bg-emerald-500 animate-pulse ml-1.5" />اجتماع نشط</Badge>}<span className="text-xs text-gray-500">{auth.label}</span></div>
        </header>
        <div className="p-4 md:p-6">
          {page === "dashboard" && <AdminDashboard {...p} />}
          {page === "meetings" && <MeetingsPage {...p} />}
          {page === "checkin" && <AdminCheckIn {...p} />}
          {page === "voting" && <AdminVoting {...p} />}
          {page === "reports" && <ReportsPage {...p} />}
        </div>
      </main>
    </div>
  );
}

/* ══════════════════ ADMIN DASHBOARD ══════════════════ */
function AdminDashboard({ meetings, activeMeeting, setPage }) {
  const totalMembers = meetings.reduce((sum, m) => sum + (m.members?.length || 0), 0);
  const totalAttended = meetings.reduce((sum, m) => sum + Object.values(m.invitations || {}).filter(i => i.scanned).length, 0);
  return (<div className="space-y-6">
    <div className="grid grid-cols-2 md:grid-cols-4 gap-4">
      <StatCard icon={Calendar} label="الاجتماعات" value={meetings.length} color="#6366f1" />
      <StatCard icon={Users} label="إجمالي المدعوين" value={totalMembers} color="#0d9488" />
      <StatCard icon={Send} label="الدعوات المُرسلة" value={meetings.reduce((s, m) => s + Object.values(m.invitations || {}).filter(i => i.sentAt).length, 0)} color="#d97706" />
      <StatCard icon={CheckCircle} label="إجمالي الحضور" value={totalAttended} color="#059669" />
    </div>
    {activeMeeting ? (
      <div className="bg-gradient-to-l from-emerald-600 to-teal-700 rounded-2xl p-6 text-white shadow-lg">
        <div className="flex items-start justify-between"><div><p className="text-teal-200 text-xs mb-1">اجتماع جارٍ</p><h3 className="text-xl font-bold">{activeMeeting.title}</h3><p className="text-teal-200 text-sm mt-1">{fmtDate(activeMeeting.date)}</p></div><div className="text-left"><p className="text-4xl font-bold">{Object.values(activeMeeting.invitations || {}).filter(i => i.scanned).length}</p><p className="text-teal-200 text-xs">حاضر من {activeMeeting.members?.length || 0}</p></div></div>
        <div className="flex gap-3 mt-5"><Btn onClick={() => setPage("checkin")} color="white" className="bg-white/20 border-0 text-white hover:bg-white/30"><ScanLine size={16} /> تسجيل الحضور</Btn><Btn onClick={() => setPage("voting")} color="white" className="bg-white/20 border-0 text-white hover:bg-white/30"><CircleDot size={16} /> التصويت</Btn></div>
      </div>
    ) : (
      <div className="bg-white rounded-2xl p-8 text-center border border-gray-100"><Calendar size={28} className="mx-auto text-gray-300 mb-3" /><h3 className="font-bold text-gray-800 mb-2">لا يوجد اجتماع نشط</h3><p className="text-gray-500 text-sm mb-4">أنشئ اجتماعاً جديداً للبدء</p><Btn onClick={() => setPage("meetings")}><Plus size={16} /> إنشاء اجتماع</Btn></div>
    )}
  </div>);
}

/* ══════════════════ MEETINGS PAGE ══════════════════ */
function MeetingsPage({ meetings, createMeeting, updateMeeting, uploadMembers, sendInvitations, startMeeting, endMeeting, showToast, setPage }) {
  const [showCreate, setShowCreate] = useState(false);
  const [activeMeetingView, setActiveMeetingView] = useState(null);
  const [form, setForm] = useState({ title: "", date: "", time: "", location: "", agenda: "" });

  const handleCreate = () => {
    if (!form.title || !form.date) return;
    const nm = createMeeting(form);
    setForm({ title: "", date: "", time: "", location: "", agenda: "" });
    setShowCreate(false);
    setActiveMeetingView(nm.id);
  };

  const statusMap = { draft: { l: "مسودة", c: "gray" }, invited: { l: "تم الدعوة", c: "yellow" }, active: { l: "جارٍ", c: "green" }, ended: { l: "منتهي", c: "blue" } };

  return (<div className="space-y-4">
    <div className="flex justify-between items-center">
      <p className="text-sm text-gray-500">{meetings.length} اجتماع</p>
      <Btn onClick={() => setShowCreate(true)}><Plus size={16} /> اجتماع جديد</Btn>
    </div>

    {meetings.length === 0 ? (
      <div className="bg-white rounded-2xl p-12 text-center border border-gray-100"><Calendar size={40} className="mx-auto text-gray-300 mb-4" /><h3 className="font-bold text-gray-800 mb-2">لا توجد اجتماعات</h3><p className="text-gray-500 text-sm mb-4">ابدأ بإنشاء اجتماع جديد</p><Btn onClick={() => setShowCreate(true)}><Plus size={16} /> اجتماع جديد</Btn></div>
    ) : (
      <div className="space-y-3">{meetings.sort((a, b) => new Date(b.createdAt) - new Date(a.createdAt)).map(mt => {
        const s = statusMap[mt.status] || statusMap.draft;
        const invs = Object.values(mt.invitations || {});
        const att = invs.filter(i => i.scanned).length;
        const sent = invs.filter(i => i.sentAt).length;
        return (<div key={mt.id} className="bg-white rounded-2xl border border-gray-100 p-5 hover:shadow-sm transition">
          <div className="flex items-start justify-between gap-4">
            <div className="flex-1 min-w-0">
              <div className="flex items-center gap-2 mb-1"><h3 className="font-bold text-gray-800">{mt.title}</h3><Badge color={s.c}>{s.l}</Badge></div>
              <div className="flex items-center gap-4 text-xs text-gray-500 mt-2 flex-wrap"><span className="flex items-center gap-1"><Calendar size={12} />{fmtDate(mt.date)}</span>{mt.time && <span className="flex items-center gap-1"><Clock size={12} />{mt.time}</span>}{mt.location && <span>{mt.location}</span>}</div>
              <div className="flex items-center gap-4 mt-3 text-xs"><span className="text-gray-500">الأعضاء: <b className="text-gray-700">{mt.members?.length || 0}</b></span><span className="text-gray-500">مُرسلة: <b className="text-amber-600">{sent}</b></span><span className="text-gray-500">حضور: <b className="text-emerald-600">{att}</b></span></div>
            </div>
            <div className="flex flex-col gap-2">
              <Btn color="white" onClick={() => setActiveMeetingView(mt.id)} className="text-xs px-3 py-1.5"><Eye size={12} /> إدارة</Btn>
              {mt.status === "invited" && <Btn color="white" onClick={() => startMeeting(mt.id)} className="text-xs px-3 py-1.5 text-emerald-700 bg-emerald-50 border-emerald-200"><PlayCircle size={12} /> بدء</Btn>}
              {mt.status === "active" && <Btn color="white" onClick={() => endMeeting(mt.id)} className="text-xs px-3 py-1.5 text-red-600 bg-red-50 border-red-200"><StopCircle size={12} /> إنهاء</Btn>}
            </div>
          </div>
        </div>);
      })}</div>
    )}

    {/* Create Meeting */}
    <Modal open={showCreate} onClose={() => setShowCreate(false)} title="إنشاء اجتماع جديد">
      <Input label="عنوان الاجتماع" value={form.title} onChange={e => setForm({ ...form, title: e.target.value })} placeholder="الجمعية العمومية العادية 2026" />
      <Input label="التاريخ" type="date" value={form.date} onChange={e => setForm({ ...form, date: e.target.value })} />
      <Input label="الوقت" type="time" value={form.time} onChange={e => setForm({ ...form, time: e.target.value })} />
      <Input label="المكان" value={form.location} onChange={e => setForm({ ...form, location: e.target.value })} placeholder="قاعة الجمعية" />
      <div className="mb-4"><label className="block text-sm font-medium text-gray-600 mb-1.5">جدول الأعمال</label><textarea value={form.agenda} onChange={e => setForm({ ...form, agenda: e.target.value })} className="w-full px-4 py-2.5 rounded-xl border border-gray-200 text-gray-800 bg-gray-50 focus:bg-white focus:border-teal-400 outline-none text-sm resize-none" rows={3} placeholder="1. التقرير المالي..." /></div>
      <Btn onClick={handleCreate} className="w-full"><Plus size={16} /> إنشاء</Btn>
    </Modal>

    {/* Meeting Detail */}
    <Modal open={!!activeMeetingView} onClose={() => setActiveMeetingView(null)} title="إدارة الاجتماع" wide>
      {activeMeetingView && <MeetingDetail meetingId={activeMeetingView} meetings={meetings} uploadMembers={uploadMembers} sendInvitations={sendInvitations} startMeeting={startMeeting} showToast={showToast} />}
    </Modal>
  </div>);
}

/* ══════════════════ MEETING DETAIL ══════════════════ */
function MeetingDetail({ meetingId, meetings, uploadMembers, sendInvitations, startMeeting, showToast }) {
  const [tab, setTab] = useState("members");
  const [showUpload, setShowUpload] = useState(false);
  const [showSMS, setShowSMS] = useState(false);
  const [uploadData, setUploadData] = useState(null);
  const [uploadErrors, setUploadErrors] = useState([]);
  const [dragOver, setDragOver] = useState(false);
  const [smsText, setSmsText] = useState("السلام عليكم {اسم_العضو}\nيسرنا دعوتكم لحضور {عنوان_الاجتماع}\nالتاريخ: {التاريخ}\nالوقت: {الوقت}\nالمكان: {المكان}\n\nرابط الدعوة الخاص بكم:\n{رابط_الدعوة}\n\nالرمز صالح للاستخدام مرة واحدة.\n\nجمعية الصفا الخيرية - صفوى");
  const [viewInv, setViewInv] = useState(null);
  const fileRef = useRef(null);

  const mt = meetings.find(m => m.id === meetingId);
  if (!mt) return null;

  const invs = Object.values(mt.invitations || {});
  const members = mt.members || [];

  const processFile = (file) => {
    if (!file?.name.match(/\.(csv|txt|xlsx?)$/i)) { setUploadErrors(["يرجى رفع ملف CSV أو Excel"]); return; }
    Papa.parse(file, {
      header: true, skipEmptyLines: true,
      complete: (res) => {
        const errs = [], mapped = [], hdrs = res.meta.fields || [];
        const nameCol = hdrs.find(h => /اسم|name|الاسم/i.test(h)) || hdrs[0];
        const phoneCol = hdrs.find(h => /جوال|هاتف|phone|mobile/i.test(h)) || hdrs[1];
        const idCol = hdrs.find(h => /هوية|هويه|national|الهوية/i.test(h));
        const noCol = hdrs.find(h => /عضوية|member/i.test(h));
        res.data.forEach((row, i) => {
          const name = row[nameCol]?.trim(), phone = row[phoneCol]?.toString().replace(/\D/g, "");
          const nationalId = idCol ? row[idCol]?.toString().replace(/\D/g, "") : "";
          const memberNo = noCol ? row[noCol]?.toString().trim() : "";
          if (!name) { errs.push(`سطر ${i + 2}: الاسم مطلوب`); return; }
          if (!phone || phone.length < 10) { errs.push(`سطر ${i + 2}: جوال غير صحيح`); return; }
          mapped.push({ name, phone, nationalId, memberNo });
        });
        setUploadData({ rows: mapped, total: res.data.length }); setUploadErrors(errs);
      },
      error: () => setUploadErrors(["فشل في قراءة الملف"])
    });
  };

  const getPreviewSMS = (member, code) => {
    return smsText.replace("{اسم_العضو}", member.name).replace("{عنوان_الاجتماع}", mt.title).replace("{التاريخ}", mt.date).replace("{الوقت}", mt.time || "—").replace("{المكان}", mt.location || "—").replace("{رابط_الدعوة}", `assembly.alsafa-charity.org.sa/invite/${code}`).replace("{الرمز}", code);
  };

  const getMemberByInv = (inv) => members.find(m => m.id === inv.memberId);

  return (<div className="space-y-4">
    {/* Meeting Info */}
    <div className="bg-gray-50 rounded-xl p-4 flex items-start justify-between">
      <div><h3 className="font-bold text-gray-800">{mt.title}</h3><p className="text-xs text-gray-500 mt-1">{fmtDate(mt.date)} {mt.time && `— ${mt.time}`} {mt.location && `— ${mt.location}`}</p></div>
      <Badge color={(mt.status === "draft" ? "gray" : mt.status === "invited" ? "yellow" : mt.status === "active" ? "green" : "blue")}>{mt.status === "draft" ? "مسودة" : mt.status === "invited" ? "تم الدعوة" : mt.status === "active" ? "جارٍ" : "منتهي"}</Badge>
    </div>

    {/* Stats */}
    <div className="grid grid-cols-3 gap-3">
      <div className="bg-white rounded-xl p-3 border border-gray-100 text-center"><p className="text-xl font-bold text-gray-800">{members.length}</p><p className="text-xs text-gray-500">عضو</p></div>
      <div className="bg-amber-50 rounded-xl p-3 border border-amber-100 text-center"><p className="text-xl font-bold text-amber-700">{invs.filter(i => i.sentAt).length}</p><p className="text-xs text-amber-600">دعوة مُرسلة</p></div>
      <div className="bg-emerald-50 rounded-xl p-3 border border-emerald-100 text-center"><p className="text-xl font-bold text-emerald-700">{invs.filter(i => i.scanned).length}</p><p className="text-xs text-emerald-600">حاضر</p></div>
    </div>

    {/* Action Buttons */}
    <div className="flex gap-2 flex-wrap">
      <Btn color="amber" onClick={() => setShowUpload(true)}><Upload size={16} /> رفع أعضاء (Excel)</Btn>
      {members.length > 0 && <Btn onClick={() => setShowSMS(true)}><Send size={16} /> إرسال الدعوات</Btn>}
      {mt.status === "invited" && members.length > 0 && <Btn color="white" onClick={() => startMeeting(mt.id)} className="text-emerald-700 bg-emerald-50 border-emerald-200"><PlayCircle size={16} /> بدء الاجتماع</Btn>}
    </div>

    {/* Tabs */}
    <div className="flex gap-2 bg-gray-100 rounded-xl p-1">
      {[{ id: "members", l: "الأعضاء" }, { id: "invitations", l: "الدعوات و QR" }].map(t => (
        <button key={t.id} onClick={() => setTab(t.id)} className={`flex-1 py-2 rounded-lg text-sm font-medium transition ${tab === t.id ? "bg-white text-gray-800 shadow-sm" : "text-gray-500"}`}>{t.l}</button>
      ))}
    </div>

    {tab === "members" && (
      members.length === 0 ? (
        <div className="bg-white rounded-xl p-8 text-center border-2 border-dashed border-gray-200"><Upload size={32} className="mx-auto text-gray-300 mb-3" /><p className="text-gray-500 text-sm mb-3">ارفع ملف Excel بالأعضاء المستحقين لهذا الاجتماع</p><Btn color="amber" onClick={() => setShowUpload(true)}><Upload size={16} /> رفع Excel</Btn></div>
      ) : (
        <div className="bg-white rounded-xl border border-gray-100 overflow-hidden"><div className="overflow-x-auto"><table className="w-full text-xs"><thead><tr className="bg-gray-50 border-b border-gray-100"><th className="text-right px-3 py-2.5 text-gray-500 font-medium">#</th><th className="text-right px-3 py-2.5 text-gray-500 font-medium">الاسم</th><th className="text-right px-3 py-2.5 text-gray-500 font-medium">الهوية</th><th className="text-right px-3 py-2.5 text-gray-500 font-medium">الجوال</th><th className="text-right px-3 py-2.5 text-gray-500 font-medium">الحالة</th></tr></thead>
          <tbody>{members.map((m, i) => { const inv = invs.find(iv => iv.memberId === m.id); return <tr key={m.id} className="border-b border-gray-50"><td className="px-3 py-2 text-gray-400">{i + 1}</td><td className="px-3 py-2 font-medium text-gray-800">{m.name}</td><td className="px-3 py-2 text-gray-500 font-mono">{m.nationalId || "—"}</td><td className="px-3 py-2 text-gray-500 font-mono" dir="ltr">{m.phone}</td><td className="px-3 py-2">{inv?.scanned ? <Badge color="green">حاضر</Badge> : inv?.sentAt ? <Badge color="yellow">مُرسلة</Badge> : <Badge color="gray">بانتظار</Badge>}</td></tr>; })}</tbody></table></div></div>
      )
    )}

    {tab === "invitations" && (
      invs.length === 0 ? <div className="bg-white rounded-xl p-8 text-center border border-gray-100"><QrCode size={32} className="mx-auto text-gray-300 mb-3" /><p className="text-gray-500 text-sm">ارفع الأعضاء أولاً لتوليد الدعوات</p></div> : (
        <div className="grid grid-cols-1 md:grid-cols-2 gap-3">{invs.map(inv => {
          const m = getMemberByInv(inv);
          return (<div key={inv.code} onClick={() => setViewInv(inv)} className={`bg-white rounded-xl border p-3 transition hover:shadow-md cursor-pointer ${inv.scanned ? "border-emerald-200 bg-emerald-50/30" : "border-gray-100"}`}>
            <div className="flex items-start gap-3"><div className="bg-white rounded-lg shadow-sm border border-gray-100 p-1 flex-shrink-0"><QRCodeSVG data={inv.code} size={64} /></div>
              <div className="flex-1 min-w-0"><h4 className="font-bold text-gray-800 text-sm truncate">{m?.name}</h4><p className="text-[11px] text-gray-500 font-mono mt-0.5" dir="ltr">{m?.phone}</p><p className="text-xs font-mono text-teal-600 mt-1 tracking-widest">{inv.code}</p>
                <div className="flex gap-1.5 mt-1.5">{inv.sentAt && <Badge color="yellow">مُرسلة</Badge>}{inv.scanned ? <Badge color="green">حاضر</Badge> : <Badge color="gray">بانتظار</Badge>}</div>
              </div></div>
          </div>);
        })}</div>
      )
    )}

    {/* Upload Excel Modal */}
    <Modal open={showUpload} onClose={() => { setShowUpload(false); setUploadData(null); setUploadErrors([]); }} title="رفع أعضاء الاجتماع" wide>
      {!uploadData ? (<div className="space-y-4">
        <div className={`border-2 border-dashed rounded-2xl p-8 text-center transition cursor-pointer ${dragOver ? "border-teal-400 bg-teal-50" : "border-gray-200 hover:border-gray-300"}`}
          onDragOver={e => { e.preventDefault(); setDragOver(true); }} onDragLeave={() => setDragOver(false)}
          onDrop={e => { e.preventDefault(); setDragOver(false); processFile(e.dataTransfer.files[0]); }}
          onClick={() => fileRef.current?.click()}>
          <input ref={fileRef} type="file" accept=".csv,.txt,.xlsx,.xls" className="hidden" onChange={e => processFile(e.target.files[0])} />
          <FileSpreadsheet size={36} className={`mx-auto mb-3 ${dragOver ? "text-teal-500" : "text-gray-300"}`} />
          <p className="font-bold text-gray-700 mb-1">اسحب الملف أو اضغط للاختيار</p><p className="text-xs text-gray-500">CSV — UTF-8</p>
        </div>
        <div className="bg-gray-50 rounded-xl p-3"><p className="text-xs text-gray-600 font-bold mb-1">صيغة الملف:</p><div className="bg-white rounded-lg p-2 font-mono text-[11px] border border-gray-200" dir="ltr"><span className="text-gray-400">الاسم,رقم_الهوية,الجوال,رقم_العضوية</span><br />أحمد العلي,1012345678,0512345678,0001</div></div>
        {uploadErrors.length > 0 && <div className="bg-red-50 rounded-xl p-3">{uploadErrors.slice(0, 5).map((e, i) => <p key={i} className="text-xs text-red-600">{e}</p>)}</div>}
      </div>) : (<div className="space-y-4">
        <div className="grid grid-cols-3 gap-3 text-center">
          <div className="bg-gray-50 rounded-xl p-3"><p className="text-xl font-bold text-gray-800">{uploadData.total}</p><p className="text-xs text-gray-500">في الملف</p></div>
          <div className="bg-emerald-50 rounded-xl p-3"><p className="text-xl font-bold text-emerald-700">{uploadData.rows.length}</p><p className="text-xs text-emerald-600">صالح</p></div>
          <div className="bg-red-50 rounded-xl p-3"><p className="text-xl font-bold text-red-600">{uploadErrors.length}</p><p className="text-xs text-red-500">خطأ</p></div>
        </div>
        <div className="bg-white rounded-xl border border-gray-200 max-h-48 overflow-y-auto"><table className="w-full text-xs"><thead className="bg-gray-50 sticky top-0"><tr><th className="text-right px-3 py-2 text-gray-500">الاسم</th><th className="text-right px-3 py-2 text-gray-500">الهوية</th><th className="text-right px-3 py-2 text-gray-500">الجوال</th></tr></thead>
          <tbody>{uploadData.rows.slice(0, 30).map((r, i) => <tr key={i} className="border-b border-gray-50"><td className="px-3 py-2">{r.name}</td><td className="px-3 py-2 font-mono">{r.nationalId || "—"}</td><td className="px-3 py-2 font-mono" dir="ltr">{r.phone}</td></tr>)}</tbody></table></div>
        <div className="flex gap-3"><Btn onClick={() => { uploadMembers(mt.id, uploadData.rows); setUploadData(null); setUploadErrors([]); setShowUpload(false); }} className="flex-1"><CheckCircle size={16} /> إضافة {uploadData.rows.length} عضو</Btn><Btn color="gray" onClick={() => { setUploadData(null); setUploadErrors([]); }}>إعادة</Btn></div>
      </div>)}
    </Modal>

    {/* SMS Modal */}
    <Modal open={showSMS} onClose={() => setShowSMS(false)} title="إرسال الدعوات" wide>
      <div className="space-y-4">
        <div className="bg-amber-50 rounded-xl p-3"><p className="text-xs text-amber-700">سيتم إرسال {invs.filter(i => !i.sentAt).length} دعوة جديدة عبر نظام الرسائل</p></div>
        <div><label className="block text-sm font-medium text-gray-600 mb-1.5">نص الرسالة</label>
          <textarea value={smsText} onChange={e => setSmsText(e.target.value)} className="w-full px-4 py-3 rounded-xl border border-gray-200 text-gray-800 bg-gray-50 focus:bg-white focus:border-teal-400 outline-none text-sm resize-none" rows={8} />
          <p className="text-[11px] text-gray-400 mt-1">المتغيرات: {"{اسم_العضو}"} {"{عنوان_الاجتماع}"} {"{التاريخ}"} {"{الوقت}"} {"{المكان}"} {"{رابط_الدعوة}"} {"{الرمز}"}</p>
        </div>
        {members[0] && invs[0] && (<div className="bg-gray-100 rounded-xl p-3"><div className="flex items-center gap-2 mb-2"><Smartphone size={14} className="text-gray-500" /><span className="text-xs font-bold text-gray-600">معاينة ({members[0].name})</span></div><div className="bg-white rounded-lg p-3 shadow-sm"><p className="text-xs text-gray-700 whitespace-pre-line leading-relaxed">{getPreviewSMS(members[0], invs[0].code)}</p></div></div>)}
        <Btn onClick={() => { sendInvitations(mt.id); setShowSMS(false); }} className="w-full"><Send size={16} /> إرسال الدعوات</Btn>
      </div>
    </Modal>

    {/* Invitation Detail */}
    <Modal open={!!viewInv} onClose={() => setViewInv(null)} title="تفاصيل الدعوة">
      {viewInv && (() => {
        const m = getMemberByInv(viewInv);
        return (<div className="space-y-5">
          <div className="flex justify-center"><div className="bg-white rounded-2xl shadow-lg border border-gray-200 p-5 inline-block"><QRCodeSVG data={viewInv.code} size={180} /></div></div>
          <div className="text-center"><h3 className="font-bold text-lg text-gray-800">{m?.name}</h3>{m?.nationalId && <p className="text-gray-400 text-xs">هوية: {m.nationalId}</p>}<p className="text-gray-500 text-sm font-mono" dir="ltr">{m?.phone}</p><p className="text-2xl font-mono font-bold text-teal-600 tracking-[0.3em] mt-2">{viewInv.code}</p></div>
          <div className="flex gap-2 justify-center">{viewInv.sentAt ? <Badge color="yellow">مُرسلة</Badge> : <Badge color="gray">لم تُرسل</Badge>}{viewInv.scanned ? <Badge color="green">حاضر {fmtTime(viewInv.scannedAt)}</Badge> : <Badge color="gray">لم يحضر</Badge>}</div>
          <Btn color="gray" onClick={() => { navigator.clipboard?.writeText(viewInv.code); showToast("تم نسخ الرمز"); }} className="w-full"><Copy size={14} /> نسخ الرمز</Btn>
        </div>);
      })()}
    </Modal>
  </div>);
}

/* ══════════════════ GATE CHECK-IN ══════════════════ */
function GateCheckIn({ activeMeeting, checkIn, showToast }) {
  const [code, setCode] = useState("");
  const [result, setResult] = useState(null);
  const [recent, setRecent] = useState([]);
  const ref = useRef(null);

  useEffect(() => { ref.current?.focus(); }, []);

  const doCheckIn = () => {
    if (!code.trim()) return;
    if (!activeMeeting) { showToast("لا يوجد اجتماع نشط", "error"); return; }
    const res = checkIn(activeMeeting.id, code.trim());
    setResult(res);
    if (res.success) { setRecent(p => [{ ...res, code: code.trim().toUpperCase(), time: new Date().toISOString() }, ...p.slice(0, 49)]); setCode(""); }
    else showToast(res.message, "error");
    setTimeout(() => { setResult(null); ref.current?.focus(); }, 2500);
  };

  if (!activeMeeting) return (<div className="max-w-lg mx-auto bg-white rounded-2xl p-12 text-center border border-gray-100 mt-8"><ScanLine size={40} className="mx-auto text-gray-300 mb-4" /><h3 className="font-bold text-gray-800 mb-2">لا يوجد اجتماع نشط حالياً</h3><p className="text-gray-500 text-sm">انتظر حتى يبدأ الأدمن الاجتماع</p></div>);

  const invs = Object.values(activeMeeting.invitations || {});
  const att = invs.filter(i => i.scanned).length;
  const total = invs.length;
  const pct = total ? Math.round((att / total) * 100) : 0;

  return (<div className="max-w-lg mx-auto space-y-5 mt-2">
    <div className="bg-gradient-to-l from-teal-700 to-emerald-800 rounded-2xl p-5 text-white">
      <p className="text-teal-200 text-xs">{activeMeeting.title}</p>
      <div className="flex items-end justify-between mt-2"><div><span className="text-4xl font-bold">{att}</span><span className="text-teal-300 text-lg mr-1">/ {total}</span></div><div className="text-left"><p className="text-3xl font-bold">{pct}%</p><p className="text-teal-300 text-xs">نسبة الحضور</p></div></div>
      <div className="mt-3 bg-white/20 rounded-full h-2.5 overflow-hidden"><div className="bg-amber-400 h-full rounded-full transition-all duration-500" style={{ width: `${pct}%` }} /></div>
    </div>

    <div className={`bg-white rounded-2xl p-6 border-2 transition ${result?.success ? "border-emerald-400 shadow-lg shadow-emerald-100" : result && !result.success ? "border-red-400" : "border-gray-100"}`}>
      <h3 className="font-bold text-gray-800 mb-3 flex items-center gap-2"><ScanLine size={18} className="text-teal-600" /> أدخل رمز الدعوة أو امسح QR</h3>
      <div className="flex gap-3"><input ref={ref} value={code} onChange={e => setCode(e.target.value.toUpperCase())} onKeyDown={e => e.key === "Enter" && doCheckIn()} placeholder="XXXXXXXX" className="flex-1 px-4 py-3.5 rounded-xl border border-gray-200 text-center font-mono text-2xl tracking-widest bg-gray-50 focus:bg-white focus:border-teal-400 outline-none" maxLength={8} dir="ltr" /><Btn onClick={doCheckIn} className="px-6"><Check size={20} /></Btn></div>
      {result?.success && <div className="mt-4 bg-emerald-50 rounded-xl p-4 flex items-center gap-3"><CheckCircle size={28} className="text-emerald-500 flex-shrink-0" /><div><p className="font-bold text-emerald-800 text-lg">{result.member?.name}</p><p className="text-xs text-emerald-600">تم تسجيل الحضور</p></div></div>}
      {result && !result.success && <div className="mt-4 bg-red-50 rounded-xl p-4 flex items-center gap-3"><XCircle size={28} className="text-red-500 flex-shrink-0" /><p className="font-medium text-red-700">{result.message}</p></div>}
    </div>

    {recent.length > 0 && <div className="bg-white rounded-2xl border border-gray-100 overflow-hidden"><div className="px-5 py-3 border-b border-gray-100 flex items-center justify-between"><h4 className="text-sm font-bold text-gray-700">آخر التسجيلات</h4><Badge color="green">{recent.length}</Badge></div>
      <div className="divide-y divide-gray-50 max-h-64 overflow-y-auto">{recent.map((r, i) => <div key={i} className="px-5 py-3 flex items-center justify-between"><div className="flex items-center gap-2"><CheckCircle size={14} className="text-emerald-500" /><span className="font-medium text-sm text-gray-800">{r.member?.name}</span></div><span className="text-xs text-gray-500">{fmtTime(r.time)}</span></div>)}</div>
    </div>}
  </div>);
}

/* ══════════════════ ADMIN CHECK-IN (reuses Gate) ══════════════════ */
function AdminCheckIn({ activeMeeting, checkIn, showToast, setPage }) {
  if (!activeMeeting) return (<div className="bg-white rounded-2xl p-12 text-center border border-gray-100"><ScanLine size={40} className="mx-auto text-gray-300 mb-4" /><h3 className="font-bold text-gray-800 mb-2">لا يوجد اجتماع نشط</h3><Btn onClick={() => setPage("meetings")} className="mt-3">الاجتماعات</Btn></div>);
  return <GateCheckIn activeMeeting={activeMeeting} checkIn={checkIn} showToast={showToast} />;
}

/* ══════════════════ VOTING ══════════════════ */
function AdminVoting({ meetings, activeMeeting, createVote, castVote, closeVote, setPage }) {
  const [showCreate, setShowCreate] = useState(false);
  const [showCast, setShowCast] = useState(null);
  const [form, setForm] = useState({ title: "", options: ["موافق", "غير موافق", "ممتنع"] });
  const [newOpt, setNewOpt] = useState("");

  if (!activeMeeting) return <div className="bg-white rounded-2xl p-12 text-center border border-gray-100"><CircleDot size={40} className="mx-auto text-gray-300 mb-4" /><h3 className="font-bold text-gray-800 mb-2">لا يوجد اجتماع نشط</h3><Btn onClick={() => setPage("meetings")} className="mt-3">الاجتماعات</Btn></div>;

  const mv = Object.values(activeMeeting.votes || {});
  const attendees = Object.values(activeMeeting.invitations || {}).filter(i => i.scanned);
  const getM = (id) => activeMeeting.members?.find(m => m.id === id);

  return (<div className="space-y-4">
    <div className="flex items-center justify-between"><p className="text-sm text-gray-500">{activeMeeting.title} — {attendees.length} حاضر</p><Btn onClick={() => setShowCreate(true)}><Plus size={16} /> تصويت جديد</Btn></div>
    {mv.length === 0 ? <div className="bg-white rounded-2xl p-12 text-center border border-gray-100"><CircleDot size={32} className="mx-auto text-gray-300 mb-3" /><p className="text-gray-500 text-sm">لا توجد تصويتات</p></div> : (
      <div className="space-y-4">{mv.map(vote => {
        const tv = Object.values(vote.results).reduce((a, b) => a + b, 0);
        return (<div key={vote.id} className="bg-white rounded-2xl border border-gray-100 p-5">
          <div className="flex items-start justify-between"><div><div className="flex items-center gap-2"><h3 className="font-bold text-gray-800">{vote.title}</h3><Badge color={vote.status === "active" ? "green" : "gray"}>{vote.status === "active" ? "جارٍ" : "مغلق"}</Badge></div><p className="text-xs text-gray-500 mt-1">{tv} / {attendees.length} صوت</p></div>
            {vote.status === "active" && <div className="flex gap-2"><Btn color="white" onClick={() => setShowCast(vote)} className="text-xs px-3 py-1.5">تصويت</Btn><Btn color="white" onClick={() => closeVote(activeMeeting.id, vote.id)} className="text-xs px-3 py-1.5 text-red-600">إغلاق</Btn></div>}
          </div>
          <div className="mt-4 space-y-2.5">{vote.options.map(opt => { const c = vote.results[opt] || 0, p = tv ? Math.round((c / tv) * 100) : 0, mx = Math.max(...Object.values(vote.results)), w = c === mx && c > 0 && vote.status === "closed"; return (<div key={opt}><div className="flex items-center justify-between text-sm mb-1"><span className={`font-medium ${w ? "text-emerald-700" : "text-gray-700"}`}>{w && "✓ "}{opt}</span><span className="text-gray-500 text-xs">{c} ({p}%)</span></div><div className="bg-gray-100 rounded-full h-2.5 overflow-hidden"><div className={`h-full rounded-full transition-all duration-700 ${w ? "bg-emerald-500" : "bg-teal-400"}`} style={{ width: `${p}%` }} /></div></div>); })}</div>
        </div>);
      })}</div>
    )}
    <Modal open={showCreate} onClose={() => setShowCreate(false)} title="إنشاء تصويت">
      <Input label="العنوان" value={form.title} onChange={e => setForm({ ...form, title: e.target.value })} placeholder="الموافقة على التقرير المالي" />
      <div className="mb-4"><label className="block text-sm font-medium text-gray-600 mb-1.5">الخيارات</label><div className="space-y-2 mb-3">{form.options.map((o, i) => <div key={i} className="flex items-center gap-2"><div className="flex-1 px-3 py-2 bg-gray-50 rounded-lg text-sm">{o}</div><button onClick={() => setForm({ ...form, options: form.options.filter((_, j) => j !== i) })} className="text-gray-400 hover:text-red-500"><X size={14} /></button></div>)}</div>
        <div className="flex gap-2"><input value={newOpt} onChange={e => setNewOpt(e.target.value)} onKeyDown={e => { if (e.key === "Enter" && newOpt.trim()) { setForm({ ...form, options: [...form.options, newOpt.trim()] }); setNewOpt(""); } }} placeholder="إضافة..." className="flex-1 px-3 py-2 rounded-lg border border-gray-200 text-sm outline-none focus:border-teal-400" /><button onClick={() => { if (newOpt.trim()) { setForm({ ...form, options: [...form.options, newOpt.trim()] }); setNewOpt(""); } }} className="px-3 py-2 bg-gray-100 rounded-lg text-gray-600 hover:bg-gray-200"><Plus size={16} /></button></div></div>
      <Btn onClick={() => { if (!form.title || form.options.length < 2) return; createVote(activeMeeting.id, form); setForm({ title: "", options: ["موافق", "غير موافق", "ممتنع"] }); setShowCreate(false); }} className="w-full">إنشاء</Btn>
    </Modal>
    <Modal open={!!showCast} onClose={() => setShowCast(null)} title={`تصويت: ${showCast?.title || ""}`}>
      {showCast && (() => {
        const [selMem, setSelMem] = useState(""); const [selOpt, setSelOpt] = useState(""); const [search, setSearch] = useState("");
        const avail = attendees.filter(a => !showCast.voters?.includes(a.memberId));
        const fil = avail.filter(a => { const m = getM(a.memberId); return m && m.name.includes(search); });
        return (<div className="space-y-4">
          <p className="text-xs text-gray-500 bg-gray-50 rounded-lg p-3">{avail.length} لم يصوت من {attendees.length}</p>
          <div><label className="block text-sm font-medium text-gray-600 mb-1.5">العضو</label><input value={search} onChange={e => setSearch(e.target.value)} placeholder="بحث..." className="w-full px-3 py-2 rounded-lg border border-gray-200 text-sm mb-2 outline-none focus:border-teal-400" /><div className="max-h-28 overflow-y-auto space-y-1 border border-gray-100 rounded-lg p-1">{fil.map(a => { const m = getM(a.memberId); return <button key={a.memberId} onClick={() => setSelMem(a.memberId)} className={`w-full text-right px-3 py-2 rounded-lg text-sm transition ${selMem === a.memberId ? "bg-teal-50 text-teal-700 font-medium" : "hover:bg-gray-50"}`}>{m?.name}</button>; })}</div></div>
          <div><label className="block text-sm font-medium text-gray-600 mb-1.5">التصويت</label><div className="grid grid-cols-1 gap-2">{showCast.options.map(o => <button key={o} onClick={() => setSelOpt(o)} className={`px-4 py-3 rounded-xl text-sm font-medium border-2 transition ${selOpt === o ? "border-teal-500 bg-teal-50 text-teal-700" : "border-gray-200 hover:border-gray-300"}`}>{o}</button>)}</div></div>
          <Btn onClick={() => { if (selMem && selOpt) { castVote(activeMeeting.id, showCast.id, selOpt, selMem); setSelMem(""); setSelOpt(""); } }} className="w-full" disabled={!selMem || !selOpt}>تسجيل التصويت</Btn>
        </div>);
      })()}
    </Modal>
  </div>);
}

/* ══════════════════ REPORTS ══════════════════ */
function ReportsPage({ meetings }) {
  const [selId, setSelId] = useState(null);
  const [tab, setTab] = useState("attendance");
  const avail = meetings.filter(m => m.status === "ended" || m.status === "active");
  if (!avail.length) return <div className="bg-white rounded-2xl p-12 text-center border border-gray-100"><FileText size={40} className="mx-auto text-gray-300 mb-4" /><h3 className="font-bold text-gray-800 mb-2">لا توجد تقارير</h3></div>;
  const mt = avail.find(m => m.id === selId) || avail[avail.length - 1];
  const invs = Object.values(mt.invitations || {});
  const mv = Object.values(mt.votes || {});
  const att = invs.filter(i => i.scanned), abs = invs.filter(i => !i.scanned);
  const getM = (id) => mt.members?.find(m => m.id === id);

  return (<div className="space-y-4">
    <div className="flex items-center gap-3 flex-wrap"><label className="text-sm font-medium text-gray-600">الاجتماع:</label>{avail.map(m => <button key={m.id} onClick={() => setSelId(m.id)} className={`px-4 py-2 rounded-xl text-sm font-medium border transition ${mt.id === m.id ? "border-teal-500 bg-teal-50 text-teal-700" : "border-gray-200 bg-white text-gray-600"}`}>{m.title}</button>)}</div>
    <div className="grid grid-cols-2 md:grid-cols-4 gap-3">
      <div className="bg-white rounded-xl p-4 border border-gray-100 text-center"><p className="text-2xl font-bold text-gray-800">{invs.length}</p><p className="text-xs text-gray-500">مدعو</p></div>
      <div className="bg-emerald-50 rounded-xl p-4 border border-emerald-100 text-center"><p className="text-2xl font-bold text-emerald-700">{att.length}</p><p className="text-xs text-emerald-600">حاضر</p></div>
      <div className="bg-red-50 rounded-xl p-4 border border-red-100 text-center"><p className="text-2xl font-bold text-red-600">{abs.length}</p><p className="text-xs text-red-500">غائب</p></div>
      <div className="bg-indigo-50 rounded-xl p-4 border border-indigo-100 text-center"><p className="text-2xl font-bold text-indigo-700">{mv.length}</p><p className="text-xs text-indigo-500">تصويتات</p></div>
    </div>
    <div className="flex gap-2 bg-gray-100 rounded-xl p-1">{[{ id: "attendance", l: "الحضور" }, { id: "voting", l: "التصويت" }].map(t => <button key={t.id} onClick={() => setTab(t.id)} className={`flex-1 py-2 rounded-lg text-sm font-medium transition ${tab === t.id ? "bg-white text-gray-800 shadow-sm" : "text-gray-500"}`}>{t.l}</button>)}</div>
    {tab === "attendance" && <div className="bg-white rounded-2xl border border-gray-100 overflow-hidden"><div className="overflow-x-auto"><table className="w-full text-sm"><thead><tr className="bg-gray-50 border-b border-gray-100"><th className="text-right px-4 py-3 text-gray-500 font-medium">#</th><th className="text-right px-4 py-3 text-gray-500 font-medium">الاسم</th><th className="text-right px-4 py-3 text-gray-500 font-medium">الهوية</th><th className="text-right px-4 py-3 text-gray-500 font-medium">الحالة</th><th className="text-right px-4 py-3 text-gray-500 font-medium">الوقت</th></tr></thead>
      <tbody>{invs.sort((a, b) => a.scanned === b.scanned ? 0 : a.scanned ? -1 : 1).map((inv, i) => { const m = getM(inv.memberId); return <tr key={inv.code} className="border-b border-gray-50"><td className="px-4 py-3 text-gray-400 text-xs">{i + 1}</td><td className="px-4 py-3 font-medium text-gray-800">{m?.name}</td><td className="px-4 py-3 text-gray-500 font-mono text-xs">{m?.nationalId || "—"}</td><td className="px-4 py-3">{inv.scanned ? <Badge color="green">حاضر</Badge> : <Badge color="red">غائب</Badge>}</td><td className="px-4 py-3 text-gray-500 text-xs">{inv.scannedAt ? fmtTime(inv.scannedAt) : "—"}</td></tr>; })}</tbody></table></div></div>}
    {tab === "voting" && <div className="space-y-4">{mv.length === 0 ? <div className="bg-white rounded-xl p-8 text-center"><p className="text-gray-500 text-sm">لا توجد تصويتات</p></div> : mv.map(vote => {
      const tv = Object.values(vote.results).reduce((a, b) => a + b, 0), mx = Math.max(...Object.values(vote.results));
      return <div key={vote.id} className="bg-white rounded-2xl border border-gray-100 p-5"><div className="flex items-center justify-between mb-4"><h4 className="font-bold text-gray-800">{vote.title}</h4><span className="text-xs text-gray-500">{tv} صوت</span></div><div className="space-y-3">{vote.options.map(o => { const c = vote.results[o] || 0, p = tv ? Math.round((c / tv) * 100) : 0, w = c === mx && c > 0; return <div key={o} className={`rounded-xl p-3 ${w ? "bg-emerald-50 border border-emerald-200" : "bg-gray-50"}`}><div className="flex items-center justify-between mb-1.5"><span className={`text-sm font-medium ${w ? "text-emerald-700" : "text-gray-700"}`}>{w && "✓ "}{o}</span><span className={`text-sm font-bold ${w ? "text-emerald-700" : "text-gray-600"}`}>{c} ({p}%)</span></div><div className="bg-white rounded-full h-2 overflow-hidden"><div className={`h-full rounded-full ${w ? "bg-emerald-500" : "bg-gray-300"}`} style={{ width: `${p}%` }} /></div></div>; })}</div></div>;
    })}</div>}
  </div>);
}
