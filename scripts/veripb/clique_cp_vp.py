"""著者：avaava791。各行の作り方を記録し、VeriPB の pol の行として書き出す（vc.py が使う）。
Lemma C check: CP over pair variables (McCormick) derives Padberg/Boros-Hammer
clique inequalities  T_a: P - a*K + a(a+1)/2 >= 0  for a multiset u (multiplicities),
where K = sum_i u_i x_i, P = sum_{i<j} u_i u_j x_ij + sum_i C(u_i,2) x_i.
Every derived line is produced ONLY by (i) nonnegative integer combination of earlier
lines/axioms, (ii) CG division (all variable coefficients divisible by g, constant floored).
The checker re-verifies every step syntactically and checks validity on all Boolean points.
Usage: python3 clique_cp.py u1 u2 ... (multiplicities)
"""
import sys, itertools
from math import comb

LOG = []   # VeriPB の導出の行（文字列）。行の番号は f の後に 1 から順に、入力の制約の数 + 行の位置
NBASE = [0]
class Line:
    __slots__ = ("c", "k", "ref")  # c: dict var->int, k: int constant;  meaning sum c[v] v + k >= 0 ; ref: VeriPB での参照（番号か "x3" などのリテラルの公理）
    def __init__(self, c, k, ref=None):
        self.c = {v: a for v, a in c.items() if a != 0}; self.k = k; self.ref = ref

def add(*terms):  # terms: (mult, Line), mult >= 0 integer
    c = {}; k = 0; ops = []
    for m, L in terms:
        assert isinstance(m, int) and m >= 0
        for v, a in L.c.items(): c[v] = c.get(v, 0) + m * a
        k += m * L.k
        if m > 0 and (L.c or L.k):
            assert L.ref is not None, ("参照の無い行", L.c, L.k)
            ops.append(str(L.ref) if m == 1 else f"{L.ref} {m} *")
    if not ops:
        return Line(c, k)
    if len(ops) == 1 and " " not in ops[0]:
        return Line(c, k, ops[0])
    expr = ops[0] + "".join(" " + o + " +" for o in ops[1:])
    LOG.append("pol " + expr); return Line(c, k, NBASE[0] + len(LOG))

def form_add(*terms):  # 比べ合わせ用（導出ではない。記録しない）
    c = {}; k = 0
    for m, L in terms:
        for v, a in L.c.items(): c[v] = c.get(v, 0) + m * a
        k += m * L.k
    return Line(c, k)

def div(L, g):
    assert g > 0 and all(a % g == 0 for a in L.c.values())
    LOG.append(f"pol {L.ref} {g} d")
    return Line({v: a // g for v, a in L.c.items()}, L.k // g, NBASE[0] + len(LOG))  # floor of constant

STEPS = 0
def rec(L):
    global STEPS; STEPS += 1; return L

def X(i): return ("x", i)
def XX(i, j): return ("xx", min(i, j), max(i, j))

def axioms(n):
    ax = {}
    for i in range(n):
        ax[("lo", i)] = Line({X(i): 1}, 0)
        ax[("hi", i)] = Line({X(i): -1}, 1)
    for i, j in itertools.combinations(range(n), 2):
        ax[("m1", i, j)] = Line({X(i): 1, XX(i, j): -1}, 0)
        ax[("m2", i, j)] = Line({X(j): 1, XX(i, j): -1}, 0)
        ax[("m3", i, j)] = Line({XX(i, j): 1, X(i): -1, X(j): -1}, 1)
        ax[("m0", i, j)] = Line({XX(i, j): 1}, 0)
    return ax

def target(u, S, a):
    c = {}
    for idx, i in enumerate(S):
        c[X(i)] = c.get(X(i), 0) + comb(u[i], 2) - a * u[i]
        for j in S[:idx]:
            c[XX(i, j)] = c.get(XX(i, j), 0) + u[i] * u[j]
    return Line(c, a * (a + 1) // 2)

def same(L, M):
    return L.c == M.c and L.k == M.k

def split(Aplus_alpha_x, Aplus_beta_1mx, A, x, alpha, beta, ax):
    """premises: A + alpha*x >= 0, A + beta*(1-x) >= 0  ->  A >= 0 (O(min) CG steps)."""
    one_minus_x = ax[("hi", x)]; xx = ax[("lo", x)]
    if alpha <= 0:  # A >= -alpha x >= 0
        return rec(add((1, Aplus_alpha_x), (-alpha if alpha < 0 else 0, xx))) if alpha < 0 else Aplus_alpha_x
    if beta <= 0:
        return rec(add((1, Aplus_beta_1mx), (-beta, one_minus_x))) if beta < 0 else Aplus_beta_1mx
    P, Q = Aplus_alpha_x, Aplus_beta_1mx
    # reduce alpha (on x side) while keeping Q fixed, if alpha <= beta; else symmetric
    if alpha <= beta:
        a = alpha
        while a > 0:
            comb_ = add((a + beta - 1, P), (1, Q))
            P = rec(div(rec(comb_), a + beta)); a -= 1
        return P
    else:
        b = beta
        while b > 0:
            comb_ = add((alpha + b - 1, Q), (1, P))
            Q = rec(div(rec(comb_), alpha + b)); b -= 1
        return Q

def derive(u):
    n = len(u); ax = axioms(n)
    S = []
    T = {0: Line({}, 0)}  # T_a(empty) = a(a+1)/2 >= 0 ; constants derived from 1>=0
    one = rec(add((1, ax[("lo", 0)]), (1, ax[("hi", 0)])))  # 1 >= 0
    def const(c):
        return rec(add((c, one))) if c > 0 else Line({}, 0)
    T = {a: const(a * (a + 1) // 2) for a in range(0, sum(u) + 1)}
    for i in range(n):
        Sp = list(S); sp = sum(u[j] for j in Sp); ui = u[i]
        Kp = Line({X(j): u[j] for j in Sp}, 0)
        # Pi_lin - K' + s'(1-x_i) >= 0  and  Pi_lin >= 0
        PiK = rec(add(*[(u[j], ax[("m3", min(i, j), max(i, j))]) for j in Sp])) if Sp else Line({X(i): 0}, 0)
        # m3 for pair (i,j): x_ij - x_i - x_j + 1 ; weighted by u_j gives Pi - s' x_i - K' + s'
        Pi0 = rec(add(*[(u[j], ax[("m0", min(i, j), max(i, j))]) for j in Sp])) if Sp else Line({}, 0)
        Kpos = rec(add(*[(u[j], ax[("lo", j)]) for j in Sp])) if Sp else Line({}, 0)          # K' >= 0
        Kup = rec(add(*[(u[j], ax[("hi", j)]) for j in Sp])) if Sp else Line({}, 0)           # s' - K' >= 0
        Ppos = rec(add(*([(u[j] * u[k], ax[("m0", min(j, k), max(j, k))]) for idx, j in enumerate(Sp) for k in Sp[:idx]]
                        + [(comb(u[j], 2), ax[("lo", j)]) for j in Sp]))) if Sp else Line({}, 0)  # P' >= 0
        # extend T_b(S') to b > s'
        def Tp(b):
            if b <= sp: return T[b]
            # T_b = T_sp + (b-sp)(sp-K') + (b-sp)(b-sp+1)/2
            return rec(add((1, T[sp]), (b - sp, Kup), (1, const((b - sp) * (b - sp + 1) // 2))))
        S = Sp + [i]; s = sp + ui
        newT = {}
        for a in range(0, s + 1):
            G = target(u, S, a)
            if a == 0:
                L = rec(add((1, Ppos), (ui, Pi0), (comb(ui, 2), ax[("lo", i)]))); assert same(L, G); newT[a] = L; continue
            # premise 2: G + a*u*x_i >= 0  from T_a(S') + u*Pi0 + C(u,2) x_i
            P2 = rec(add((1, Tp(a)), (ui, Pi0), (comb(ui, 2), ax[("lo", i)])))
            beta = a * ui
            chk = form_add((1, G), (beta, ax[("lo", i)]))  # G + beta x_i  (as a form)
            assert same(P2, chk), "premise2 mismatch"
            # premise 1: G + alpha*(1-x_i) >= 0
            if a >= ui:
                P1 = rec(add((1, Tp(a - ui)), (ui, PiK)))
                alpha = ui * sp + comb(ui, 2) - a * ui
            else:
                c1 = ((ui - a) * (ui - a - 1)) // 2
                P1 = rec(add((1, Ppos), (ui, PiK), (ui - a, Kpos), (c1, ax[("lo", i)]), (a * (a + 1) // 2, ax[("hi", i)])))
                alpha = ui * sp
            # P1 should equal G + alpha*(1-x_i)
            chk1 = form_add((1, G), (alpha, ax[("hi", i)])) if alpha >= 0 else None
            if alpha >= 0:
                assert same(P1, chk1), ("premise1 mismatch", a, ui, sp)
            else:
                # P1 = G - |alpha|(1-x_i)  => G = P1 + |alpha|(1-x_i)
                L = rec(add((1, P1), (-alpha, ax[("hi", i)]))); assert same(L, G); newT[a] = L; continue
            # split on x_i: A + beta x >= 0 (P2), A + alpha (1-x) >= 0 (P1)
            L = split(P2, P1, G, i, beta, alpha, ax)
            assert same(L, G), ("split result mismatch", a)
            newT[a] = L
        T = newT
    return T, S

def check_bool(u, L):
    n = len(u)
    for bits in itertools.product((0, 1), repeat=n):
        val = L.k
        for v, a in L.c.items():
            if v[0] == "x": val += a * bits[v[1]]
            else: val += a * bits[v[1]] * bits[v[2]]
        if val < 0: return False
    return True

if __name__ == "__main__":
    u = [int(t) for t in sys.argv[1:]] or [1, 1, 1, 1]
    T, S = derive(u)
    s = sum(u)
    ok = all(same(T[a], target(u, S, a)) for a in T)
    okb = all(check_bool(u, T[a]) for a in T) if len(u) <= 14 else None
    # square: (sum u_i sigma_i)^2 >= (s mod 2)  <=>  T_{floor((s-1)/2)} + T_{floor(s/2)} combination
    print(f"u={u} s={s} all T_a derived exactly: {ok}; valid on Boolean points: {okb}; CP steps={STEPS}")
