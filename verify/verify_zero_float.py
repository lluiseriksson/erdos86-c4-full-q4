"""
AST-Audited Zero-Float Exact Rational Verifier for Erdős Problem #86:
  pi_e(C_4) <= exact rational < 5956 / 10000 = 1489 / 2500 = 0.5956

Pure Python 3 standard library only. ZERO floating-point literals, ZERO float names.
Uses exact integer arithmetic with common denominator L_4 * D^2 = 384 * 10^12
and Python fractions.Fraction for all final comparisons and pigeonhole tail inequalities.
"""
import ast
import hashlib
import itertools
import json
import os
import sys
import time
from fractions import Fraction


def ast_zero_float_self_audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=__file__)
    float_lits = 0
    float_names = 0
    banned = {"float", "math", "numpy", "scipy", "Decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            float_lits += 1
        elif isinstance(node, ast.Name) and node.id in banned:
            float_names += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    float_names += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                float_names += 1
    assert float_lits == 0 and float_names == 0, f"AST audit failed: {float_lits}, {float_names}"
    print("AST ZERO-FLOAT SELF-AUDIT: float_literals=0, float_names=0 -> PASS")


def fmt_dec(fr, digits=8):
    neg = fr < 0
    a = -fr if neg else fr
    scale = 10 ** digits
    val = (a.numerator * scale) // a.denominator
    whole = val // scale
    rem = val % scale
    return f"{'-' if neg else ''}{whole}.{rem:0{digits}d}"


def main():
    t0 = time.monotonic_ns()
    ast_zero_float_self_audit()

    cert_path = os.path.join(os.path.dirname(__file__), "..", "certs", "cert_erdos86_c4_q4.json")
    raw = open(cert_path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    print(f"Certificate: {os.path.basename(cert_path)} ({len(raw):,} bytes), SHA-256={sha}")

    D = int(cert["D"])
    D2 = D * D
    L4 = int(cert["L4"])
    assert D == 1000000 and L4 == 384
    target = Fraction(int(cert["target_num"]), int(cert["target_den"]))
    S_flag = list(cert["S_flag"])
    S_enum = list(cert["S_enum"])
    S_flag_set = set(S_flag)
    S_enum_set = set(S_enum)
    assert S_flag_set.issubset(S_enum_set)
    q3_to_sf = {cid: pos for pos, cid in enumerate(S_flag)}

    # 1. Build Q3 geometry and C4-free isomorphism classes
    edges3 = [(u, v) for u in range(8) for v in range(u + 1, 8) if (u ^ v).bit_count() == 1]
    e2i3 = {e: i for i, e in enumerate(edges3)}
    vautos3 = []
    for mask in range(8):
        for perm in itertools.permutations(range(3)):
            vmp = tuple(sum((1 << i) for i in range(3) if (v >> perm[i]) & 1) ^ mask for v in range(8))
            emp = tuple(e2i3[(min(vmp[u], vmp[v]), max(vmp[u], vmp[v]))] for u, v in edges3)
            vautos3.append((vmp, emp))

    c4_masks = []
    for d1 in range(3):
        for d2 in range(d1 + 1, 3):
            d3 = 3 - d1 - d2
            for b in (0, 1):
                base = b << d3
                es = [
                    (base, base | (1 << d1)),
                    (base, base | (1 << d2)),
                    (base | (1 << d1), base | (1 << d1) | (1 << d2)),
                    (base | (1 << d2), base | (1 << d1) | (1 << d2)),
                ]
                m = 0
                for u, v in es:
                    if u > v:
                        u, v = v, u
                    m |= 1 << e2i3[(u, v)]
                c4_masks.append(m)
    c4_masks = sorted(c4_masks)
    assert len(c4_masks) == 6

    valid3_mask = [all((c & fm) != fm for fm in c4_masks) for c in range(4096)]
    valid3 = [c for c in range(4096) if valid3_mask[c]]
    assert len(valid3) == 2902

    canon3 = [-1] * 4096
    reps3 = []
    stabs3_ve = []
    for c in valid3:
        if canon3[c] != -1:
            continue
        cid = len(reps3)
        reps3.append(c)
        st = []
        for vmp, emp in vautos3:
            nc = 0
            for i in range(12):
                if (c >> i) & 1:
                    nc |= 1 << emp[i]
            canon3[nc] = cid
            if nc == c:
                st.append((vmp, emp))
        stabs3_ve.append(st)
    n_q3 = len(reps3)
    assert n_q3 == 99
    print(f"Q3 C4-free classes: {n_q3} (labeled valid={len(valid3)}, forbidden C4 masks={len(c4_masks)})")

    # 2. Exact Q3 functionals B3_num[cid] with exact denominator 48 * D^2
    # dens(H3) = popcount(c)/12 = (4 * popcount(c) * D^2) / (48 * D^2)
    B3_num = [4 * reps3[cid].bit_count() * D2 for cid in range(n_q3)]

    for blk in cert["q3_blocks"]:
        s, m, t = int(blk["s"]), int(blk["m"]), int(blk["t"])
        V = [[int(x) for x in row] for row in blk["V"]]
        es = [(u, v) for u in range(1 << s) for v in range(u + 1, 1 << s) if (u ^ v).bit_count() == 1]
        em = [(u, v) for u in range(1 << m) for v in range(u + 1, 1 << m) if (u ^ v).bit_count() == 1]
        es_in_em = [em.index(e) for e in es]
        flags = [c for c in range(1 << len(em)) if sum((1 << j) for j, ei in enumerate(es_in_em) if (c >> ei) & 1) == t]
        if m == 2:
            flags = [c for c in flags if c != 15]
        nf = len(flags)
        f2i = {c: i for i, c in enumerate(flags)}
        for row in V:
            assert len(row) == nf
        G = [[sum(row[a] * row[b] for row in V) for b in range(nf)] for a in range(nf)]

        theta_list = []
        for v0 in range(8):
            for sc in itertools.permutations(range(3), s):
                rem = [c for c in range(3) if c not in sc]
                ab = []
                for Ac in itertools.combinations(rem, m - s):
                    rem2 = [c for c in rem if c not in Ac]
                    for Bc in itertools.combinations(rem2, m - s):
                        cA, cB = list(sc) + list(Ac), list(sc) + list(Bc)
                        vA = [v0 ^ sum((1 << cA[j]) for j in range(m) if (b >> j) & 1) for b in range(1 << m)]
                        vB = [v0 ^ sum((1 << cB[j]) for j in range(m) if (b >> j) & 1) for b in range(1 << m)]
                        eA = tuple(e2i3[(min(vA[u], vA[v]), max(vA[u], vA[v]))] for u, v in em)
                        eB = tuple(e2i3[(min(vB[u], vB[v]), max(vB[u], vB[v]))] for u, v in em)
                        ab.append((eA, eB))
                vs = [v0 ^ sum((1 << sc[j]) for j in range(s) if (b >> j) & 1) for b in range(1 << s)]
                es_emb = tuple(e2i3[(min(vs[u], vs[v]), max(vs[u], vs[v]))] for u, v in es)
                theta_list.append((es_emb, ab))
        assert len(theta_list) * len(theta_list[0][1]) == 48

        for cid, Hc in enumerate(reps3):
            acc = 0
            for es_emb, ab in theta_list:
                sv = sum((1 << j) for j, ei in enumerate(es_emb) if (Hc >> ei) & 1)
                if sv != t:
                    continue
                for eA, eB in ab:
                    ca = sum((1 << j) for j, ei in enumerate(eA) if (Hc >> ei) & 1)
                    cb = sum((1 << j) for j, ei in enumerate(eB) if (Hc >> ei) & 1)
                    acc += G[f2i[ca]][f2i[cb]]
            B3_num[cid] += acc

    # 3. Verify (0,2) Q4 block (15x15) and its exact integer envelope w02_num
    edges2 = [(u, v) for u in range(4) for v in range(u + 1, 4) if (u ^ v).bit_count() == 1]
    e2i2 = {e: i for i, e in enumerate(edges2)}
    V02 = [[int(x) for x in row] for row in cert["V02"]]
    w02_num = [int(x) for x in cert["w02_num"]]
    assert len(w02_num) == 15
    for row in V02:
        assert len(row) == 15
    G02 = [[sum(row[a] * row[b] for row in V02) for b in range(15)] for a in range(15)]
    env02_checked = 0
    for a in range(15):
        for b in range(a, 15):
            assert 2 * G02[a][b] <= w02_num[a] + w02_num[b], f"Q02 envelope failed at ({a},{b})"
            env02_checked += 1

    # Add exact W02_q3 envelope to B3_tail_num[cid] (same denominator 48 * D^2!)
    B3_tail_num = list(B3_num)
    for cid, Hc in enumerate(reps3):
        acc_w = 0
        for v0 in range(8):
            for c1, c2 in itertools.permutations(range(3), 2):
                vs = [v0, v0 ^ (1 << c1), v0 ^ (1 << c2), v0 ^ (1 << c1) ^ (1 << c2)]
                m2 = 0
                for j, (u, v) in enumerate(edges2):
                    e = e2i3[(min(vs[u], vs[v]), max(vs[u], vs[v]))]
                    if (Hc >> e) & 1:
                        m2 |= 1 << j
                acc_w += w02_num[m2]
        B3_tail_num[cid] += acc_w

    # 4. Verify Q2 -> Q3 blocks and exact integer per-face envelope u_num (nonneg)
    base_e3 = [e2i3[e] for e in edges2]
    wing_e3 = [e2i3[(u + 4, v + 4)] for u, v in edges2] + [e2i3[(v, v + 4)] for v in range(4)]

    vautos2 = []
    for mask in range(4):
        for perm in itertools.permutations(range(2)):
            vmp = tuple(sum((1 << i) for i in range(2) if (v >> perm[i]) & 1) ^ mask for v in range(4))
            emp2 = tuple(e2i2[(min(vmp[u], vmp[v]), max(vmp[u], vmp[v]))] for u, v in edges2)
            wmp = tuple(emp2[i] for i in range(4)) + tuple(4 + vmp[v] for v in range(4))
            vautos2.append((vmp, emp2, wmp))

    q2_reps = []
    q2_to_rep = [None] * 16
    q2_stabs = []
    for c in range(15):
        if q2_to_rep[c] is not None:
            continue
        tid = len(q2_reps)
        q2_reps.append(c)
        st = []
        for vmp, emp2, wmp in vautos2:
            nc = sum((1 << emp2[i]) for i in range(4) if (c >> i) & 1)
            if nc == c:
                st.append(wmp)
            if q2_to_rep[nc] is None:
                inv_w = [0] * 8
                for i in range(8):
                    inv_w[wmp[i]] = i
                q2_to_rep[nc] = (tid, tuple(inv_w))
        q2_stabs.append(st)

    def make_q3_mask(m2, w8):
        c = 0
        for i in range(4):
            if (m2 >> i) & 1:
                c |= 1 << base_e3[i]
        for i in range(8):
            if (w8 >> i) & 1:
                c |= 1 << wing_e3[i]
        return c

    u_num = [int(x) for x in cert["u_num"]]
    assert len(u_num) == len(S_flag)
    assert all(x >= 0 for x in u_num)

    env_q2_checked = 0
    # Precompute stabilizer-averaged exact integer Q2 tables with denominator L4 * D^2 = 384 * D^2
    # Each Q2 triple contributes (1 / (24 * |Stab|)) * sum_{g in Stab} G[g*a][g*b]
    # = ((16 // |Stab|) / 384) * sum_{g in Stab} G[g*a][g*b]
    q2_tab_by_tid = {}
    q2_w2i_by_tid = {}
    for blk in cert["q2_blocks"]:
        tid = int(blk["tid"])
        rep = int(blk["rep"])
        assert q2_reps[tid] == rep
        wlist = [int(w) for w in blk["wlist"]]
        expected_wlist = [w for w in range(256) if canon3[make_q3_mask(rep, w)] in S_flag_set]
        assert wlist == expected_wlist
        nf = len(wlist)
        fpos = [q3_to_sf[canon3[make_q3_mask(rep, w)]] for w in wlist]
        V = [[int(x) for x in row] for row in blk["V"]]
        for row in V:
            assert len(row) == nf
        G = [[sum(row[a] * row[b] for row in V) for b in range(nf)] for a in range(nf)]
        for a in range(nf):
            fa = fpos[a]
            for b in range(a, nf):
                fb = fpos[b]
                assert 2 * G[a][b] <= u_num[fa] + u_num[fb], f"Q2 envelope fail tid={tid} ({a},{b})"
                env_q2_checked += 1
        st = q2_stabs[tid]
        assert 16 % len(st) == 0
        mult = 16 // len(st)
        w2i = {w: i for i, w in enumerate(wlist)}
        st_idx = [[w2i[sum((1 << wmp[i]) for i in range(8) if (w >> i) & 1)] for w in wlist] for wmp in st]
        tab = [[0] * nf for _ in range(nf)]
        for a in range(nf):
            for b in range(nf):
                s_val = 0
                for s_row in st_idx:
                    s_val += G[s_row[a]][s_row[b]]
                tab[a][b] = mult * s_val
        q2_tab_by_tid[tid] = tab
        q2_w2i_by_tid[tid] = w2i

    print(f"Exact integer envelope checks: Q02={env02_checked}, Q2->Q3={env_q2_checked} -> ALL PASS")

    # 5. Verify all 15 Case-2 pigeonhole tail inequalities in exact Fraction arithmetic
    out_idx = [cid for cid in range(n_q3) if cid not in S_enum_set]
    mid_idx = [cid for cid in S_enum if cid not in S_flag_set]
    M_out = max(Fraction(B3_tail_num[cid], 48 * D2) for cid in out_idx)
    M_mid = max(Fraction(B3_tail_num[cid], 48 * D2) for cid in mid_idx) if mid_idx else M_out
    M_flag = {}
    for mf in range(1, 5):
        M_flag[mf] = max(
            Fraction(B3_tail_num[cid], 48 * D2) + Fraction(mf - 1, 6) * Fraction(u_num[pos], D2)
            for pos, cid in enumerate(S_flag)
        )

    max_tail = Fraction(0)
    worst_pair = None
    tail_cnt = 0
    for mf in range(5):
        for me in range(5 - mf):
            k = 8 - mf - me
            assert k >= 4
            val = Fraction(me, 8) * M_mid + Fraction(k, 8) * M_out
            if mf > 0:
                val += Fraction(mf, 8) * M_flag[mf]
            assert val <= target, f"Tail fail at ({mf},{me},{k}): {fmt_dec(val)}"
            if val > max_tail:
                max_tail = val
                worst_pair = (mf, me, k)
            tail_cnt += 1
    assert tail_cnt == 15
    print(f"M_out={fmt_dec(M_out)}, M_mid={fmt_dec(M_mid)}")
    print(f"M_flag[1..4]={[fmt_dec(M_flag[i], 6) for i in range(1, 5)]}")
    print(f"Case-2 Pigeonhole Tail (15/15 exact Fraction inequalities): PASS, max={max_tail} ({fmt_dec(max_tail)}) at {worst_pair}")

    # 6. Exhaustive Case-1 opposite-pair Q4 certification in exact integer arithmetic (denom = 384 * D^2)
    # Build fast lookup tables for cross Q3-facets, Q2->Q3 triples, and (0,2) pairs!
    cross_q3_maps = []
    for c_fix in range(3):
        rem = [c for c in range(3) if c != c_fix] + [3]
        for b_fix in (0, 1):
            base = b_fix << c_fix
            verts = [base | sum((1 << rem[j]) for j in range(3) if (x >> j) & 1) for x in range(8)]
            em = []
            for idx3, (u, v) in enumerate(edges3):
                vu, vv = verts[u], verts[v]
                if vu > vv:
                    vu, vv = vv, vu
                if vv < 8:
                    em.append((idx3, 0, e2i3[(vu, vv)]))
                elif vu >= 8:
                    em.append((idx3, 1, e2i3[(vu - 8, vv - 8)]))
                else:
                    em.append((idx3, 2, vu))
            cross_q3_maps.append(em)

    cf_bot = [[0] * 4096 for _ in range(6)]
    cf_top = [[0] * 4096 for _ in range(6)]
    cf_mat = [[0] * 256 for _ in range(6)]
    for fi, em in enumerate(cross_q3_maps):
        for c in range(4096):
            mb = 0
            mt = 0
            for idx3, st_kind, sb in em:
                if st_kind == 0 and (c >> sb) & 1:
                    mb |= 1 << idx3
                elif st_kind == 1 and (c >> sb) & 1:
                    mt |= 1 << idx3
            cf_bot[fi][c] = mb
            cf_top[fi][c] = mt
        for m in range(256):
            mm = 0
            for idx3, st_kind, sb in em:
                if st_kind == 2 and (m >> sb) & 1:
                    mm |= 1 << idx3
            cf_mat[fi][m] = mm

    def q4_edge_bit(u, v):
        if u > v:
            u, v = v, u
        if v < 8:
            return (0, e2i3[(u, v)])
        elif u >= 8:
            return (1, e2i3[(u - 8, v - 8)])
        else:
            return (2, u)

    # Precompute bit-part extractors for (c0, c1, m) so we NEVER build a 32-bit int per bit!
    # Actually splitting each tuple of bits into (bot_lut[c0], top_lut[c1], mat_lut[m]) makes extraction 3 array lookups!!
    def make_3way_luts(bit_tuples):
        b_lut = [0] * 4096
        t_lut = [0] * 4096
        m_lut = [0] * 256
        b_bits = [(j, b) for j, (kind, b) in enumerate(bit_tuples) if kind == 0]
        t_bits = [(j, b) for j, (kind, b) in enumerate(bit_tuples) if kind == 1]
        m_bits = [(j, b) for j, (kind, b) in enumerate(bit_tuples) if kind == 2]
        if b_bits:
            for c in range(4096):
                v = 0
                for j, b in b_bits:
                    if (c >> b) & 1:
                        v |= 1 << j
                b_lut[c] = v
        if t_bits:
            for c in range(4096):
                v = 0
                for j, b in t_bits:
                    if (c >> b) & 1:
                        v |= 1 << j
                t_lut[c] = v
        if m_bits:
            for m in range(256):
                v = 0
                for j, b in m_bits:
                    if (m >> b) & 1:
                        v |= 1 << j
                m_lut[m] = v
        return b_lut, t_lut, m_lut

    # 24 Q2->Q3 triples
    m2_comp_lut = []
    m2_tab_lut = []
    for m2 in range(16):
        if m2 == 15:
            m2_comp_lut.append([-1] * 256)
            m2_tab_lut.append(None)
            continue
        tid, inv_w = q2_to_rep[m2]
        if tid in q2_w2i_by_tid:
            w2i = q2_w2i_by_tid[tid]
            row = [-1] * 256
            for x in range(256):
                nx = 0
                for i in range(8):
                    if (x >> i) & 1:
                        nx |= 1 << inv_w[i]
                if nx in w2i:
                    row[x] = w2i[nx]
            m2_comp_lut.append(row)
            m2_tab_lut.append(q2_tab_by_tid[tid])
        else:
            m2_comp_lut.append([-1] * 256)
            m2_tab_lut.append(None)

    triples_luts = []
    for cs in itertools.combinations(range(4), 2):
        rem = [c for c in range(4) if c not in cs]
        cA, cB = rem[0], rem[1]
        for fA in (0, 1):
            for fB in (0, 1):
                base = (fA << cA) | (fB << cB)
                vC = [base | sum((1 << cs[j]) for j in range(2) if (b >> j) & 1) for b in range(4)]
                vA = [v ^ (1 << cA) for v in vC]
                vB = [v ^ (1 << cB) for v in vC]
                eC = [q4_edge_bit(vC[u], vC[v]) for u, v in edges2]
                eWA = [q4_edge_bit(vA[u], vA[v]) for u, v in edges2] + [q4_edge_bit(vC[v], vA[v]) for v in range(4)]
                eWB = [q4_edge_bit(vB[u], vB[v]) for u, v in edges2] + [q4_edge_bit(vC[v], vB[v]) for v in range(4)]
                triples_luts.append((make_3way_luts(eC), make_3way_luts(eWA), make_3way_luts(eWB)))

    # 192 rooted Q2's and 384 (0,2) pairs -> group by vertex v0 (16 vertices x 24 perms = 384)!
    # Even faster: at fixed (c0, c1), precompute the bot|top base of all 192 rooted Q2's, and only OR with mat_lut[m]!
    rq2_luts = []
    rq2_idx = {}
    for v0 in range(16):
        for c1_d, c2_d in itertools.permutations(range(4), 2):
            vs = [v0, v0 ^ (1 << c1_d), v0 ^ (1 << c2_d), v0 ^ (1 << c1_d) ^ (1 << c2_d)]
            e4 = [q4_edge_bit(vs[u], vs[v]) for u, v in edges2]
            rq2_idx[(v0, c1_d, c2_d)] = len(rq2_luts)
            rq2_luts.append(make_3way_luts(e4))

    # Notice: each unordered pair {c1,c2} vs {c3,c4} appears twice (AB and BA), and G02 is symmetric!
    # So sum over all 384 (v0, c1, c2, c3, c4) of G02[a][b] == 2 * sum over 192 half-pairs (c1 < c3? No, {c1,c2} < {c3,c4})!
    # Let's keep 192 pairs with factor 2 (since G02[a][b] == G02[b][a])!
    pair02_half = []
    for v0 in range(16):
        for c1_d, c2_d, c3_d, c4_d in itertools.permutations(range(4)):
            if min(c1_d, c2_d) < min(c3_d, c4_d):
                pair02_half.append((rq2_idx[(v0, c1_d, c2_d)], rq2_idx[(v0, c3_d, c4_d)]))
    assert len(pair02_half) == 192
    G02_2 = [[2 * G02[a][b] for b in range(15)] for a in range(15)]

    # Precompute B3_num[canon3[c]] for fast lookup!
    B3_by_mask = [B3_num[canon3[c]] if valid3_mask[c] else -1 for c in range(4096)]

    # Exact integer ceiling target: target_int = target * 384 * D^2
    # Wait: target = 5956 / 10000 -> target * 384 * 10^12 = 5956 * 384 * 10^8 is an EXACT integer!
    assert (int(cert["target_num"]) * L4 * D2) % int(cert["target_den"]) == 0
    target_int = (int(cert["target_num"]) * L4 * D2) // int(cert["target_den"])

    vl = [c for c in valid3 if canon3[c] in S_enum_set]
    n_reps = 0
    max_q4_int = -10 ** 30

    # Local bindings for tight inner loop speed
    _canon3 = canon3
    _valid3_mask = valid3_mask
    _B3_by_mask = B3_by_mask
    _m2_comp_lut = m2_comp_lut
    _m2_tab_lut = m2_tab_lut
    _G02_2 = G02_2

    for cid0 in S_enum:
        c0 = reps3[cid0]
        st0 = stabs3_ve[cid0]
        seen_c1 = set()
        b0_0, b0_1, b0_2, b0_3, b0_4, b0_5 = (cf_bot[fi][c0] for fi in range(6))
        b3_c0 = B3_num[cid0]
        for c1 in vl:
            cid1 = _canon3[c1]
            if cid1 < cid0 or c1 in seen_c1:
                continue
            st01 = []
            for vmp, emp in st0:
                nc1 = 0
                for i in range(12):
                    if (c1 >> i) & 1:
                        nc1 |= 1 << emp[i]
                seen_c1.add(nc1)
                if nc1 == c1:
                    st01.append(vmp)

            bt0 = b0_0 | cf_top[0][c1]
            bt1 = b0_1 | cf_top[1][c1]
            bt2 = b0_2 | cf_top[2][c1]
            bt3 = b0_3 | cf_top[3][c1]
            bt4 = b0_4 | cf_top[4][c1]
            bt5 = b0_5 | cf_top[5][c1]
            cm0, cm1, cm2, cm3, cm4, cm5 = cf_mat[0], cf_mat[1], cf_mat[2], cf_mat[3], cf_mat[4], cf_mat[5]

            valid_m = [
                m for m in range(256)
                if _valid3_mask[bt0 | cm0[m]]
                and _valid3_mask[bt1 | cm1[m]]
                and _valid3_mask[bt2 | cm2[m]]
                and _valid3_mask[bt3 | cm3[m]]
                and _valid3_mask[bt4 | cm4[m]]
                and _valid3_mask[bt5 | cm5[m]]
            ]
            if not valid_m:
                continue
            if len(st01) == 1:
                ms = valid_m
            else:
                seen_m = set()
                ms = []
                for m in valid_m:
                    if m in seen_m:
                        continue
                    ms.append(m)
                    for vmp in st01:
                        nm = 0
                        for v in range(8):
                            if (m >> v) & 1:
                                nm |= 1 << vmp[v]
                        seen_m.add(nm)

            # Precompute (c0, c1) parts for triples and rq2!
            tr_pre = []
            for (cb, ct, cm_c), (ab, at, am_a), (bb, bt_b, bm_b) in triples_luts:
                tr_pre.append((cb[c0] | ct[c1], cm_c, ab[c0] | at[c1], am_a, bb[c0] | bt_b[c1], bm_b))
            rq_base = [rb[c0] | rt[c1] for rb, rt, _ in rq2_luts]
            rq_mluts = [rm for _, _, rm in rq2_luts]

            b3_pair = b3_c0 + B3_num[cid1]
            for m in ms:
                n_reps += 1
                total = (
                    b3_pair
                    + _B3_by_mask[bt0 | cm0[m]]
                    + _B3_by_mask[bt1 | cm1[m]]
                    + _B3_by_mask[bt2 | cm2[m]]
                    + _B3_by_mask[bt3 | cm3[m]]
                    + _B3_by_mask[bt4 | cm4[m]]
                    + _B3_by_mask[bt5 | cm5[m]]
                )
                # Q2 -> Q3 (24 triples)
                for c_bt, c_ml, a_bt, a_ml, b_bt, b_ml in tr_pre:
                    mC = c_bt | c_ml[m]
                    comp = _m2_comp_lut[mC]
                    ca = comp[a_bt | a_ml[m]]
                    if ca >= 0:
                        cb_v = comp[b_bt | b_ml[m]]
                        if cb_v >= 0:
                            total += _m2_tab_lut[mC][ca][cb_v]
                # (0,2) block (192 symmetric half-pairs * 2 = 384 terms)
                rq_m = [rq_base[i] | rq_mluts[i][m] for i in range(192)]
                for ia, ib in pair02_half:
                    total += _G02_2[rq_m[ia]][rq_m[ib]]

                if total > max_q4_int:
                    max_q4_int = total
                assert total <= target_int, f"Case-1 violation: {total} > {target_int}"

    max_q4_fr = Fraction(max_q4_int, L4 * D2)
    overall = max(max_q4_fr, max_tail)
    margin = target - overall

    # 7. Exact integer/Fraction finite-n diagonal constants (Proposition 2.2)
    K3_num = 0
    for blk in cert["q3_blocks"]:
        V = [[int(x) for x in row] for row in blk["V"]]
        nf = len(V[0])
        K3_num += max(sum(row[a] * row[a] for row in V) for a in range(nf))
    K02_num = max(G02[a][a] for a in range(15))
    K23_num = 0
    for blk in cert["q2_blocks"]:
        V = [[int(x) for x in row] for row in blk["V"]]
        nf = len(V[0])
        K23_num = max(K23_num, max(sum(row[a] * row[a] for row in V) for a in range(nf)))
    C_num = K3_num + 5 * K02_num + K23_num
    K3_fr = Fraction(K3_num, D2)
    K02_fr = Fraction(K02_num, D2)
    K23_fr = Fraction(K23_num, D2)
    C_fr = Fraction(C_num, D2)
    assert overall + C_fr / (627 - 3) < Fraction(3, 5)
    assert overall + C_fr / (626 - 3) >= Fraction(3, 5)
    # Exact threshold for < 1489/2500 = 0.5956:
    n_596 = 4
    while overall + C_fr / (n_596 - 3) >= Fraction(596, 1000):
        n_596 += 1

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"Case-1 Opposite-Pair Exhaustive Q4 Check: {n_reps:,} reps -> ALL PASS")
    print(f"  Exact Case-1 Q4 max : {max_q4_fr} ({fmt_dec(max_q4_fr)})")
    print(f"  Exact Tail max      : {max_tail} ({fmt_dec(max_tail)})")
    print(f"  Overall Exact Bound : {overall} ({fmt_dec(overall)})")
    print(f"  Clean Target        : {target} ({fmt_dec(target)})")
    print(f"  Exact Margin        : +{margin} (+{fmt_dec(margin)})")
    print(f"  Exact Finite-n Const: K3={K3_num}/{D2}, K02={K02_num}/{D2}, K23={K23_num}/{D2}, C={C_num}/{D2}")
    print(f"  Exact Finite-n <3/5 : n >= 627 PASS (n=626 fails); <0.596 for n >= {n_596}")
    print(f"ALL CHECKS PASSED IN EXACT RATIONAL ARITHMETIC ({elapsed_ms} ms)")


if __name__ == "__main__":
    main()
