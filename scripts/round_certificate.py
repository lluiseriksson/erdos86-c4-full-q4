import hashlib, itertools, json, os, time
import numpy as np

t0 = time.time()
D = 10**6
D2 = D * D

edges3 = [(u, v) for u in range(8) for v in range(u+1, 8) if (u^v).bit_count() == 1]
e2i3 = {e: i for i, e in enumerate(edges3)}
vautos3 = []
for mask in range(8):
    for perm in itertools.permutations(range(3)):
        vmp = tuple(sum((1<<i) for i in range(3) if (v>>perm[i])&1) ^ mask for v in range(8))
        emp = tuple(e2i3[(min(vmp[u], vmp[v]), max(vmp[u], vmp[v]))] for u, v in edges3)
        vautos3.append((vmp, emp))

c4_masks = []
for d1 in range(3):
    for d2 in range(d1+1, 3):
        d3 = 3 - d1 - d2
        for b in (0, 1):
            base = b << d3
            es = [(base, base|(1<<d1)), (base, base|(1<<d2)),
                  (base|(1<<d1), base|(1<<d1)|(1<<d2)), (base|(1<<d2), base|(1<<d1)|(1<<d2))]
            m = 0
            for u, v in es:
                if u > v: u, v = v, u
                m |= 1 << e2i3[(u, v)]
            c4_masks.append(m)
c4_masks = sorted(c4_masks)
valid3_mask = [all((c & fm) != fm for fm in c4_masks) for c in range(4096)]
valid3 = [c for c in range(4096) if valid3_mask[c]]
canon3 = [-1] * 4096
reps3 = []
for c in valid3:
    if canon3[c] != -1: continue
    cid = len(reps3); reps3.append(c)
    for vmp, emp in vautos3:
        nc = 0
        for i in range(12):
            if (c >> i) & 1: nc |= 1 << emp[i]
        canon3[nc] = cid

edges2 = [(u, v) for u in range(4) for v in range(u+1, 4) if (u^v).bit_count() == 1]
e2i2 = {e: i for i, e in enumerate(edges2)}
base_e3 = [e2i3[e] for e in edges2]
wing_e3 = [e2i3[(u+4, v+4)] for u, v in edges2] + [e2i3[(v, v+4)] for v in range(4)]

vautos2 = []
for mask in range(4):
    for perm in itertools.permutations(range(2)):
        vmp = tuple(sum((1<<i) for i in range(2) if (v>>perm[i])&1) ^ mask for v in range(4))
        emp2 = tuple(e2i2[(min(vmp[u], vmp[v]), max(vmp[u], vmp[v]))] for u, v in edges2)
        wmp = tuple(emp2[i] for i in range(4)) + tuple(4 + vmp[v] for v in range(4))
        vautos2.append((vmp, emp2, wmp))

q2_reps = []; q2_to_rep = [None]*16
for c in range(15):
    if q2_to_rep[c] is not None: continue
    tid = len(q2_reps); q2_reps.append(c)
    for vmp, emp2, wmp in vautos2:
        nc = sum((1 << emp2[i]) for i in range(4) if (c >> i) & 1)
        if q2_to_rep[nc] is None:
            inv_w = [0]*8
            for i in range(8): inv_w[wmp[i]] = i
            q2_to_rep[nc] = (tid, tuple(inv_w))

def make_q3_mask(m2, w8):
    c = 0
    for i in range(4):
        if (m2 >> i) & 1: c |= 1 << base_e3[i]
    for i in range(8):
        if (w8 >> i) & 1: c |= 1 << wing_e3[i]
    return c

def gram_factor_int(Q, D_scale=D, tol=1e-11):
    Q = 0.5 * (Q + Q.T)
    evals, evecs = np.linalg.eigh(Q)
    rows = []
    for ev, vec in zip(evals, evecs.T):
        if ev <= tol: continue
        row = [int(round(D_scale * np.sqrt(ev) * float(x))) for x in vec]
        if any(row):
            rows.append(row)
    return rows

npz_path = r"C:\Users\lluis\.gemini\antigravity\brain\213144a0-ca09-438a-be25-23a465e6733d\scratch\best_c4_edge_q4_02_sf36.npz"
data = np.load(npz_path)
S_flag = [int(x) for x in data["S_flag"].tolist()]
S_enum = [int(x) for x in data["S_enum"].tolist()]
S_flag_set = set(S_flag)
q3_to_sf = {cid: pos for pos, cid in enumerate(S_flag)}

q3_meta = [(0, 1, 0), (1, 2, 0), (1, 2, 1)]
q3_blocks = []
for i, (s, m, t) in enumerate(q3_meta):
    V = gram_factor_int(data[f"Q3_{i}"])
    q3_blocks.append({"s": s, "m": m, "t": t, "V": V})

# (0,2) Q4 block (15x15) + integer envelope w02_num
V02 = gram_factor_int(data["Q02"])
G02 = np.array(V02, dtype=object).T @ np.array(V02, dtype=object) if V02 else np.zeros((15, 15), dtype=object)
w02_float = data["w02"]
w02_num = [int(round(D2 * float(x))) for x in w02_float]
# Enforce 2 * G02[a, b] <= w02_num[a] + w02_num[b] identically in Z!
for _ in range(5):
    changed = False
    for a in range(15):
        if w02_num[a] < int(G02[a, a]):
            w02_num[a] = int(G02[a, a]); changed = True
    for a in range(15):
        for b in range(a + 1, 15):
            rhs = w02_num[a] + w02_num[b]
            lhs = 2 * int(G02[a, b])
            if lhs > rhs:
                diff = lhs - rhs
                inc = (diff + 1) // 2
                w02_num[a] += inc
                w02_num[b] += inc
                changed = True
    if not changed: break
for a in range(15):
    for b in range(a, 15):
        assert 2 * int(G02[a, b]) <= w02_num[a] + w02_num[b]

# Q2 -> Q3 blocks + integer envelope u_num (nonneg)
u_float = data["u_F"]
u_num = [max(0, int(round(D2 * float(x)))) for x in u_float]
q2_blocks = []
for tid, rep in enumerate(q2_reps):
    key = f"Q2_{tid}"
    if key not in data: continue
    wlist = [w for w in range(256) if canon3[make_q3_mask(rep, w)] in S_flag_set]
    fpos = [q3_to_sf[canon3[make_q3_mask(rep, w)]] for w in wlist]
    V = gram_factor_int(data[key])
    nf = len(wlist)
    if V:
        Va = np.array(V, dtype=object)
        G = Va.T @ Va
        for a in range(nf):
            fa = fpos[a]
            if u_num[fa] < int(G[a, a]):
                u_num[fa] = int(G[a, a])
        for a in range(nf):
            fa = fpos[a]
            for b in range(a + 1, nf):
                fb = fpos[b]
                lhs = 2 * int(G[a, b])
                rhs = u_num[fa] + u_num[fb]
                if lhs > rhs:
                    diff = lhs - rhs
                    if fa == fb:
                        u_num[fa] += (diff + 1) // 2
                    else:
                        inc = (diff + 1) // 2
                        u_num[fa] += inc
                        u_num[fb] += inc
    q2_blocks.append({"tid": tid, "rep": rep, "wlist": wlist, "V": V})

cert = {
    "problem": "Erdos #86: pi_e(C_4) in Q_n (Full-Q4 Two-Tier Opposite-Face Pigeonhole + (0,2) Block)",
    "D": D,
    "L4": 384,
    "target_num": 5956,
    "target_den": 10000,
    "S_flag": S_flag,
    "S_enum": S_enum,
    "u_num": u_num,
    "w02_num": w02_num,
    "V02": V02,
    "q3_blocks": q3_blocks,
    "q2_blocks": q2_blocks,
}

out_dir = r"C:\Trabajo\erdos86-c4-full-q4\certs"
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, "cert_erdos86_c4_q4.json")
raw = json.dumps(cert, separators=(",", ":")).encode("utf-8")
with open(out_path, "wb") as f:
    f.write(raw)
sha = hashlib.sha256(raw).hexdigest()
print(f"Wrote {out_path} ({len(raw):,} bytes), SHA-256={sha} [{time.time()-t0:.2f}s]")
for b in q3_blocks:
    print(f"  Q3 ({b['s']},{b['m']}) t={b['t']}: rank={len(b['V'])} dim={len(b['V'][0]) if b['V'] else 0}")
print(f"  Q02: rank={len(V02)} dim=15")
for b in q2_blocks:
    print(f"  Q2 tid={b['tid']} rep={b['rep']}: rank={len(b['V'])} dim={len(b['wlist'])}")
