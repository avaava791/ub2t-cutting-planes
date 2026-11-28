"""vc.py : U5 の鎖を拡張つきの CP（F′ = F ＋ 全ての対の AND ＋ 各節の 3 つ組の AND）で VeriPB に書く。
部品 1（U5 の段 1〜4）：I − Q − 2t ≥ 0（d = 1）を導く。部品 2（補題 C3）：σᵀAσ ≥ −B_cert(K)。差 Gap = I + B_cert/2 − 2t。
著者：avaava791。
局所の事実（節の 7 変数：x 3 つ、対 3 つ、3 つ組 1 つの上の妥当な不等式）は、節の 3 変数での場合分け（補題 S）と、
葉（3 変数を全て固定）での LP の非負の結合（有理数で厳密に確かめ、整数倍して除算で戻す）で CP の導出にする。
使い方：python vc.py part1 <n> <e> <seed>   /   python vc.py gap <n> <e> <seed> <K>   /   python vc.py full <n> <e> <seed> <K>"""
import sys, os, json, time, itertools, random, zlib, subprocess, math
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)   # ub.py・clique_cp_vp.py は同じフォルダ
import clique_cp_vp as cc
import ub as UB
VP = os.environ.get('VERIPB', 'veripb');   # 環境変数 VERIPB か PATH の veripb
WORK = os.path.join(H, "work"); os.makedirs(WORK, exist_ok=True)
Line, add, div = cc.Line, cc.add, cc.div

# ---------- 変数と線形化 ----------
def X(i): return ('x', i)
def Y(i, j): return ('xx', min(i, j), max(i, j))
def T3(c): return ('t3', c)


class Model:
    def __init__(self, n, F):
        self.n, self.F = n, F
        self.pairs = list(itertools.combinations(range(n), 2))
        self.vid = {}
        for i in range(n): self.vid[X(i)] = i + 1
        for k, (i, j) in enumerate(self.pairs): self.vid[Y(i, j)] = n + 1 + k
        base = n + len(self.pairs)
        for c in range(len(F)): self.vid[T3(c)] = base + 1 + c
        self.rows = []; self.ref = {}

    def name(self, v): return f'x{self.vid[v]}'

    def lit(self, v, neg=False): return ('~' if neg else '') + self.name(v)

    def input(self, key, L):
        if key not in self.ref:
            self.rows.append(L); self.ref[key] = len(self.rows)
        L.ref = self.ref[key]; return L

    def opb(self, L):
        terms = ' '.join(f'{"+" if a > 0 else ""}{a} {self.name(v)}' for v, a in sorted(L.c.items(), key=lambda t: self.vid[t[0]]))
        return (terms + ' ' if terms else '') + f'>= {-L.k} ;'


def lin_mul(f, g):
    """多重線形の積：f, g は {単項式（変数の添字の frozenset）: 係数}。x² = x"""
    h = {}
    for a, ca in f.items():
        for b, cb in g.items():
            m = a | b; h[m] = h.get(m, 0) + ca * cb
    return {m: c for m, c in h.items() if c}


def lit_poly(l):
    v = abs(l) - 1
    return {frozenset([v]): 1} if l > 0 else {frozenset(): 1, frozenset([v]): -1}


def to_line(poly, model, clause_vars=None, c=None):
    """多重線形の多項式を F′ の変数の 1 次式（Line）に：次数 1 → x、2 → 対、3 → 節 c の 3 つ組"""
    co = {}; k = 0
    for m, a in poly.items():
        s = sorted(m)
        if len(s) == 0: k += a
        elif len(s) == 1: co[X(s[0])] = co.get(X(s[0]), 0) + a
        elif len(s) == 2: co[Y(*s)] = co.get(Y(*s), 0) + a
        elif len(s) == 3:
            assert c is not None and tuple(s) == tuple(sorted(clause_vars)); co[T3(c)] = co.get(T3(c), 0) + a
        else: raise ValueError(m)
    return Line(co, k)


# ---------- 局所の公理 ----------
def local_axioms(model, c):
    """節 c の局所の公理（参照つき）：McCormick（3 対）、3 つ組の定義、節、リテラルの公理、1 ≥ 0"""
    F = model.F; vs = sorted(abs(l) - 1 for l in F[c]); a, b, d = vs; ax = []
    for (i, j) in ((a, b), (a, d), (b, d)):
        ax.append(model.input(('m1', i, j), Line({X(i): 1, Y(i, j): -1}, 0)))
        ax.append(model.input(('m2', i, j), Line({X(j): 1, Y(i, j): -1}, 0)))
        ax.append(model.input(('m3', i, j), Line({Y(i, j): 1, X(i): -1, X(j): -1}, 1)))
    t = T3(c)
    ax.append(model.input(('t1', c), Line({Y(a, b): 1, t: -1}, 0)))              # τ ≤ y_ab
    ax.append(model.input(('t2', c), Line({X(d): 1, t: -1}, 0)))                 # τ ≤ x_d
    ax.append(model.input(('t3', c), Line({t: 1, Y(a, b): -1, X(d): -1}, 1)))    # τ ≥ y_ab + x_d − 1
    cl = to_line(lin_mul(lin_mul(lit_poly(F[c][0]), {frozenset(): 1}), {frozenset(): 1}), model)
    cl = add_lines([to_line(lit_poly(l), model) for l in F[c]]); cl = Line(cl.c, cl.k - 1)   # t_C − 1 ≥ 0
    ax.append(model.input(('cl', c), cl))
    for v in [X(a), X(b), X(d), Y(a, b), Y(a, d), Y(b, d), t]:
        ax.append(Line({v: 1}, 0, model.lit(v))); ax.append(Line({v: -1}, 1, model.lit(v, True)))
    return ax, (a, b, d)


def add_lines(Ls):
    co = {}; k = 0
    for L in Ls:
        for v, a in L.c.items(): co[v] = co.get(v, 0) + a
        k += L.k
    return Line(co, k)


ONE = [None]
def one_line(model):
    if ONE[0] is None:
        ONE[0] = add((1, Line({X(0): 1}, 0, model.lit(X(0)))), (1, Line({X(0): -1}, 1, model.lit(X(0), True))))
    return ONE[0]


def leaf(target, ax, model):
    """葉：target を ax の非負の有理数の結合 ＋ 非負の定数 で書き、整数倍して導き、除算で戻す"""
    vars_ = sorted({v for L in ax + [target] for v in L.c}, key=str)
    Aeq = np.array([[L.c.get(v, 0) for L in ax] for v in vars_], dtype=float)
    beq = np.array([target.c.get(v, 0) for v in vars_], dtype=float)
    kvec = np.array([L.k for L in ax], dtype=float)
    res = linprog(np.zeros(len(ax)) + 1e-3, A_eq=Aeq, b_eq=beq, A_ub=kvec[None, :], b_ub=[target.k], bounds=[(0, None)] * len(ax), method='highs')
    assert res.status == 0, ('葉の LP が解けない', target.c, target.k)
    lam = [Fr(x).limit_denominator(64) if x > 1e-9 else Fr(0) for x in res.x]
    assert all(sum(lam[i] * ax[i].c.get(v, 0) for i in range(len(ax))) == target.c.get(v, 0) for v in vars_), '有理数化の失敗'
    ksum = sum(lam[i] * ax[i].k for i in range(len(ax))); assert ksum <= target.k
    D = math.lcm(*[x.denominator for x in lam if x]) if any(lam) else 1
    terms = [(int(lam[i] * D), ax[i]) for i in range(len(ax)) if lam[i]]
    slack = int(D * target.k - D * ksum)          # 非負の整数（D·ksum は整数）
    if slack: terms.append((slack, one_line(model)))
    L = add(*terms)
    if D > 1: L = div(L, D)
    assert L.c == target.c and L.k == target.k, ('葉の導出の不一致', L.c, L.k, target.c, target.k)
    return L


def prove_local(target, ax, xv, model, M=None, fixed=()):
    """節の 3 変数 xv での場合分け。fixed は (変数, 値)。target は場合分けの項（M·x または M·(1 − x)）を足す前の式"""
    if M is None:
        M = 2 * (sum(abs(a) for a in target.c.values()) + abs(target.k)) + 8
    if len(fixed) == len(xv):
        t2 = Line(dict(target.c), target.k)
        for (v, val) in fixed:
            if val == 1: t2 = Line({**t2.c, X(v): t2.c.get(X(v), 0) - M}, t2.k + M)    # + M(1 − x)
            else: t2 = Line({**t2.c, X(v): t2.c.get(X(v), 0) + M}, t2.k)                # + M x
        return leaf(t2, ax, model)
    v = xv[len(fixed)]
    P1 = prove_local(target, ax, xv, model, M, fixed + ((v, 1),))      # 現在の式 + M(1 − x_v) ≥ 0
    P0 = prove_local(target, ax, xv, model, M, fixed + ((v, 0),))      # 現在の式 + M x_v ≥ 0
    cur = Line(dict(target.c), target.k)
    for (u, val) in fixed:
        if val == 1: cur = Line({**cur.c, X(u): cur.c.get(X(u), 0) - M}, cur.k + M)
        else: cur = Line({**cur.c, X(u): cur.c.get(X(u), 0) + M}, cur.k)
    axd = {('hi', v): Line({X(v): -1}, 1, model.lit(X(v), True)), ('lo', v): Line({X(v): 1}, 0, model.lit(X(v)))}
    L = cc.split(P0, P1, cur, v, M, M, axd)
    assert L.c == {a: b for a, b in cur.c.items() if b} and L.k == cur.k, '場合分けの不一致'
    return L


# ---------- 部品 1 ----------
def part1(n, F, sets):
    model = Model(n, F); cc.LOG.clear()
    for (i, j) in model.pairs:      # 入力の順を固定（対の McCormick を先に全部）
        model.input(('m1', i, j), Line({X(i): 1, Y(i, j): -1}, 0)); model.input(('m2', i, j), Line({X(j): 1, Y(i, j): -1}, 0))
        model.input(('m3', i, j), Line({Y(i, j): 1, X(i): -1, X(j): -1}, 1))
    for c in range(len(F)): local_axioms(model, c)
    cc.NBASE[0] = len(model.rows); ONE[0] = None
    zline, t0neg, t0pos = {}, {}, {}
    for c, cl in enumerate(F):
        ax, xv = local_axioms(model, c); vs = sorted(abs(l) - 1 for l in cl)
        L = [lit_poly(l) for l in cl]
        e2 = {}
        for p, q in itertools.combinations(L, 2):
            for m, a in lin_mul(p, q).items(): e2[m] = e2.get(m, 0) + a
        e3 = lin_mul(lin_mul(L[0], L[1]), L[2])
        z = dict(e2)
        for m, a in e3.items(): z[m] = z.get(m, 0) - 3 * a
        z = {m: a for m, a in z.items() if a}
        t0 = lin_mul(lin_mul({frozenset(): 1, **{m: -a for m, a in L[0].items() if m}} if False else neg1(L[0]), neg1(L[1])), neg1(L[2]))
        zline[c] = prove_local(to_line(z, model, vs, c), ax, xv, model)                         # z_C ≥ 0
        t0negL = to_line({m: -a for m, a in t0.items()}, model, vs, c)
        t0neg[c] = prove_local(t0negL, ax, xv, model)                                             # −[t=0] ≥ 0（節を使う）
        t0pos[c] = prove_local(to_line(t0, model, vs, c), ax, xv, model)                          # [t=0] ≥ 0
    # 偶数組ごと：Σ_E z ≥ 0 ＋ Σ_E (−[t=0]) ≥ 0 → N_E − |E| + 2(R − W) ≥ 0、2 で割る、2 倍、Σ_E [t=0] ≥ 0 を足す → Σ_E z ≥ 1
    used = set(); per = []
    for E in sets:
        used.update(E)
        A1 = add(*[(1, zline[c]) for c in E], *[(1, t0neg[c]) for c in E])
        A2 = div(A1, 2)
        A3 = add((2, A2), *[(1, t0pos[c]) for c in E])
        per.append(A3)
    # 全体：Σ_sets Σ_E z ≥ t、組に入らない節の z ≥ 0、3·Σ(−[t=0]) ≥ 0 → (L − Q)/2 ≥ t。2 倍して L − Q − 2t ≥ 0。I − L ≥ 0（箱）を足す
    S = add(*[(1, p) for p in per], *[(1, zline[c]) for c in range(len(F)) if c not in used], *[(3, t0neg[c]) for c in range(len(F))])
    S2 = add((2, S))
    D = [0] * n
    for cl in F:
        for l in cl: D[abs(l) - 1] += 1 if l > 0 else -1
    box = []
    for v in range(n):      # I − L の v の部分：|D_v| − (2x_v − 1)D_v ≥ 0
        if D[v] > 0: box.append((2 * D[v], Line({X(v): -1}, 1, model.lit(X(v), True))))
        elif D[v] < 0: box.append((-2 * D[v], Line({X(v): 1}, 0, model.lit(X(v)))))
    final = add((1, S2), *box)
    # 期待の式：I − Q − 2t ≥ 0（Q は節の中の 3 対の σσ の和の線形化）
    Q = {}
    for cl in F:
        for p, q in itertools.combinations(cl, 2):
            sp = {frozenset(): -1, frozenset([abs(p) - 1]): 2} if p > 0 else {frozenset(): 1, frozenset([abs(p) - 1]): -2}
            sq = {frozenset(): -1, frozenset([abs(q) - 1]): 2} if q > 0 else {frozenset(): 1, frozenset([abs(q) - 1]): -2}
            for m, a in lin_mul(sp, sq).items(): Q[m] = Q.get(m, 0) + a
    I = sum(abs(d) for d in D); t = len(sets)
    expect = to_line({m: -a for m, a in Q.items()}, model); expect = Line(expect.c, expect.k + I - 2 * t)
    return model, final, expect, dict(I=I, t=t, lines=len(cc.LOG))


def neg1(p):
    """1 − ℓ"""
    q = {frozenset(): 1}
    for m, a in p.items(): q[m] = q.get(m, 0) - a
    return {m: a for m, a in q.items() if a}


def write_and_check(model, checks, tag, conclusion='NONE'):
    opb = os.path.join(WORK, f'vc_{tag}.opb'); prf = opb + '.pbp'
    nv = max(model.vid.values())
    with open(opb, 'w') as f:
        f.write(f'* #variable= {nv} #constraint= {len(model.rows)} #equal= 0 intsize= 12\n' + '\n'.join(model.opb(L) for L in model.rows) + '\n')
    with open(prf, 'w') as f:
        f.write(f'pseudo-Boolean proof version 2.0\nf {len(model.rows)}\n' + '\n'.join(cc.LOG) + '\n')
        for L, ref in checks: f.write(f'ia {model.opb(L)} {ref}\n')   # 含意（VeriPB は右辺が負の行を 0 に丸めるので、導いた行が目標より強いことがある）
        f.write(f'output NONE\nconclusion {conclusion}\nend pseudo-Boolean proof\n')
    t0 = time.time(); r = subprocess.run([VP, opb, prf], capture_output=True, text=True, timeout=7200)
    acc = 'Verification succeeded.' in r.stdout + r.stderr
    size = os.path.getsize(prf)
    if acc:
        for p in (opb, prf): os.remove(p)
    return acc, round(time.time() - t0, 1), size, (r.stdout + r.stderr)[-200:] if not acc else ''


def instance(n, e, seed, k=4):
    m = int(round(n ** e)); F = UB.rand3(n, m, zlib.crc32(f'vc|{n}|{e:.2f}|{seed}'.encode()))
    E = UB.pair_edges(F); sets = UB.greedy_sets(F, k, E)
    return F, sets


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'gaptable': pass
    else: n = int(sys.argv[2]); e = float(sys.argv[3]); seed = int(sys.argv[4]); F, sets = instance(n, e, seed)
    if cmd == 'part1':
        t0 = time.time(); model, final, expect, info = part1(n, F, sets); tder = time.time() - t0
        acc, vs, size, tail = write_and_check(model, [(expect, final.ref)], f'p1_{n}_{e}_{seed}')
        rec = dict(part=1, n=n, e=e, seed=seed, m=len(F), **info, accepted=acc, derive_sec=round(tder, 1), vp_sec=vs, proof_bytes=size, tail=tail)
        open(os.path.join(H, 'vc.jsonl'), 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec))


# ---------- 部品 2 の数値（B_cert）と Gap ----------
def A_matrix(n, F):
    A = np.zeros((n, n), dtype=np.int64)
    for cl in F:
        for p, q in itertools.combinations(cl, 2):
            i, j = abs(p) - 1, abs(q) - 1; s = (1 if p > 0 else -1) * (1 if q > 0 else -1)
            A[i, j] += s; A[j, i] += s
    return A


def cert(A, K, eta=Fr(1, 100)):
    """系 C3 の手順：M′ = λ′I + A、w_k = √μ_k v_k を分母 K で丸めた u_k、E = M′ − Σ u_k u_kᵀ/K²。σᵀAσ ≥ −B_cert"""
    n = len(A); lam = float(np.linalg.eigvalsh(-A.astype(float))[-1])
    lamp = Fr(math.ceil((lam + float(eta)) * 100), 100)
    Mp = A.astype(float) + float(lamp) * np.eye(n)
    mu, V = np.linalg.eigh(Mp); U = []
    for k in range(n):
        if mu[k] <= 1e-12: continue
        u = [int(round(K * math.sqrt(mu[k]) * V[i, k])) for i in range(n)]
        if any(u): U.append(u)
    q = lamp.denominator; p = lamp.numerator
    # 整数の行列：K²q·M′ = qΣuuᵀ + Ê
    Mint = [[K * K * q * int(A[i, j]) + (K * K * p if i == j else 0) for j in range(n)] for i in range(n)]
    Ehat = [[Mint[i][j] - q * sum(u[i] * u[j] for u in U) for j in range(n)] for i in range(n)]
    par = sum(sum(abs(x) for x in u) % 2 for u in U)
    lower = -K * K * p * n + sum(Ehat[i][i] for i in range(n)) - sum(abs(Ehat[i][j]) for i in range(n) for j in range(n) if i != j) + q * par
    Bcert = Fr(-lower, K * K * q)
    return dict(lam=lam, lamp=lamp, U=U, Ehat=Ehat, q=q, p=p, K=K, Bcert=Bcert, s_max=max(sum(abs(x) for x in u) for u in U), n_sq=len(U))


def gap_row(n, e, seed, Ks=(4, 8, 16)):
    F, sets = instance(n, e, seed); A = A_matrix(n, F)
    D = [0] * n
    for cl in F:
        for l in cl: D[abs(l) - 1] += 1 if l > 0 else -1
    I = sum(abs(d) for d in D); t = len(sets)
    lamA = float(np.linalg.eigvalsh(-A.astype(float))[-1])
    row = dict(n=n, e=e, seed=seed, m=len(F), t=t, I=I, lamA=lamA, gap_spec=I + lamA * n / 2 - 2 * t)
    for K in Ks:
        c = cert(A, K); row[f'Bcert_K{K}'] = float(c['Bcert']); row[f'gap_K{K}'] = float(I + c['Bcert'] / 2 - 2 * t)
        row[f'smax_K{K}'] = c['s_max']; row[f'nsq_K{K}'] = c['n_sq']
    row['gap_spec_over_m'] = row['gap_spec'] / len(F)
    return row


if __name__ == '__main__' and sys.argv[1] == 'gaptable':
    out = open(os.path.join(H, 'vc_gap.jsonl'), 'a')
    for n in (30, 40, 50, 60):
        for e in (1.5, 1.6, 1.7, 1.8):
            for seed in range(3):
                r = gap_row(n, e, seed); out.write(json.dumps(r) + '\n'); out.flush(); print(json.dumps(r), flush=True)


# ---------- 部品 2 の導出（系 C2・C3） ----------
def square_line(model, u_signed):
    """(Σ u_i σ_i)² ≥ (s mod 2) を補題 C（clique_cp の derive）で導く。負の係数は McCormick の公理の付け替え（系 C2）"""
    idx = [i for i in range(model.n) if u_signed[i] != 0]
    mult = [abs(u_signed[i]) for i in idx]; flip = [u_signed[i] < 0 for i in idx]; s = sum(mult)
    R = lambda key: model.ref[key]

    def axioms(nn):
        ax = {}
        for vi, a in enumerate(idx):
            lo = Line({X(vi): 1}, 0, model.lit(X(a), flip[vi])); hi = Line({X(vi): -1}, 1, model.lit(X(a), not flip[vi]))
            ax[('lo', vi)] = lo; ax[('hi', vi)] = hi
        for vi, vj in itertools.combinations(range(nn), 2):
            a, b = idx[vi], idx[vj]; fi, fj = flip[vi], flip[vj]
            rm1, rm2, rm3, ry = R(('m1', a, b)), R(('m2', a, b)), R(('m3', a, b)), model.lit(Y(a, b))
            mp = {(False, False): (rm1, rm2, rm3, ry), (True, False): (rm3, ry, rm1, rm2),
                  (False, True): (ry, rm3, rm2, rm1), (True, True): (rm2, rm1, ry, rm3)}[(fi, fj)]
            ax[('m1', vi, vj)] = Line({X(vi): 1, ('xx', vi, vj): -1}, 0, mp[0])
            ax[('m2', vi, vj)] = Line({X(vj): 1, ('xx', vi, vj): -1}, 0, mp[1])
            ax[('m3', vi, vj)] = Line({('xx', vi, vj): 1, X(vi): -1, X(vj): -1}, 1, mp[2])
            ax[('m0', vi, vj)] = Line({('xx', vi, vj): 1}, 0, mp[3])
        return ax
    orig = cc.axioms; cc.axioms = axioms
    try:
        T, S = cc.derive(mult)
    finally:
        cc.axioms = orig
    if s % 2 == 1:
        L = add((8, T[(s - 1) // 2]))
    else:
        L = add((4, T[s // 2 - 1]), (4, T[s // 2]))
    # 期待の式：(Σ u σ)² の線形化 − (s mod 2) ≥ 0
    sig = {}
    for i in idx:
        sig[frozenset()] = sig.get(frozenset(), 0) - u_signed[i]; sig[frozenset([i])] = sig.get(frozenset([i]), 0) + 2 * u_signed[i]
    sq = lin_mul(sig, sig); expect = to_line(sq, model); expect = Line(expect.c, expect.k - (s % 2))
    return L, expect


def part2(model, A, K):
    c = cert(A, K); n = model.n; terms = []; checks = []
    for u in c['U']:
        L, ex = square_line(model, u); checks.append((ex, L.ref)); terms.append((c['q'], L))
    for i, j in model.pairs:
        e = c['Ehat'][i][j]
        if e > 0:     # σσ + 1 ≥ 0 = 2·m3 + 2·(y ≥ 0)
            base = add((2, Line({}, 0, model.ref[('m3', i, j)]) if False else model.rows[model.ref[('m3', i, j)] - 1]), (2, Line({Y(i, j): 1}, 0, model.lit(Y(i, j)))))
            terms.append((2 * e, base))
        elif e < 0:   # 1 − σσ ≥ 0 = 2·m1 + 2·m2
            base = add((2, model.rows[model.ref[('m1', i, j)] - 1]), (2, model.rows[model.ref[('m2', i, j)] - 1]))
            terms.append((-2 * e, base))
    final = add(*terms)
    # 期待：K²q·σᵀAσ の線形化 + K²q·B_cert ≥ 0、σᵀAσ = 2Q
    poly = {}
    for i, j in model.pairs:
        if A[i, j]:
            si = {frozenset(): -1, frozenset([i]): 2}; sj = {frozenset(): -1, frozenset([j]): 2}
            for mm, a in lin_mul(si, sj).items(): poly[mm] = poly.get(mm, 0) + a * 2 * int(A[i, j]) * K * K * c['q']
    expect = to_line(poly, model); Bq = c['Bcert'] * K * K * c['q']; assert Bq.denominator == 1
    expect = Line(expect.c, expect.k + int(Bq))
    return final, expect, checks, c


if __name__ == '__main__' and sys.argv[1] == 'full':
    K = int(sys.argv[5]); t0 = time.time()
    model, f1, ex1, info = part1(n, F, sets)
    A = A_matrix(n, F); n1 = len(cc.LOG)
    f2, ex2, sqchecks, c = part2(model, A, K)
    tder = time.time() - t0
    CORR = os.environ.get('CORRUPT', '')
    if CORR == 't': ex1 = Line(ex1.c, ex1.k - 2)          # 目標の t を 1 増やす（I − Q − 2(t+1) ≥ 0）
    if CORR == 'B': ex2 = Line(ex2.c, ex2.k - K * K * c['q'])   # B_cert を 1 減らす
    acc, vs, size, tail = write_and_check(model, [(ex1, f1.ref), (ex2, f2.ref)] + sqchecks, f'full_{n}_{e}_{seed}_{K}')
    gap = info['I'] + float(c['Bcert']) / 2 - 2 * info['t']
    info.pop('lines'); rec = dict(part='1+2', n=n, e=e, seed=seed, m=len(F), K=K, **info, part1_lines=n1, total_lines=len(cc.LOG), n_squares=len(c['U']), s_max=c['s_max'],
               Bcert=float(c['Bcert']), lamA_n_half=c['lam'] * n / 2, gap=gap, accepted=acc, derive_sec=round(tder, 1), vp_sec=vs, proof_bytes=size, tail=tail)
    open(os.path.join(H, 'vc.jsonl'), 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec))
