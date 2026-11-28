"""ub.py : FKO 型の証拠（偶奇の合わない偶数組の族）を小さい k で作り、検査器で検算し、条件が成り立つ最小の密度を測る。vc.py はランダムな式の生成（rand3）と族の構成（pair_edges、greedy_sets）を使う。
著者：avaava791。
使い方：python ub.py scan <k> <n,n,...>   （出力 ub_scan.jsonl に逐次、再開可）
        python ub.py check <k> <n> <e> <seed>  （1 例の証拠を作り、検査器と壊した証明の拒否を確かめる。n ≤ 200 なら LDLᵀ も書き出す）"""
import sys, os, json, random, zlib, math, itertools
from fractions import Fraction
import numpy as np
H = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(H, 'ub_scan.jsonl')


def rand3(n, m, seed):
    R = random.Random(seed)
    return [tuple(v * (1 if R.random() < .5 else -1) for v in R.sample(range(1, n + 1), 3)) for _ in range(m)]


def is_even(cls):
    cnt = {}
    for c in cls:
        for l in c:
            cnt[abs(l)] = cnt.get(abs(l), 0) + 1
    return all(x % 2 == 0 for x in cnt.values())


def odd_neg(cls):
    return sum(l < 0 for c in cls for l in c) % 2 == 1


def pair_edges(F):
    """2 変数を共有する節の対を、差 {a,b} ごとに集める。返り値 {(a,b): [(i,j), ...]}（a < b）"""
    bucket = {}
    for i, c in enumerate(F):
        vs = sorted(abs(l) for l in c)
        for p in ((vs[0], vs[1], vs[2]), (vs[0], vs[2], vs[1]), (vs[1], vs[2], vs[0])):
            bucket.setdefault((p[0], p[1]), []).append((i, p[2]))
    E = {}
    for key, lst in bucket.items():
        for (i, a), (j, b) in itertools.combinations(lst, 2):
            if a != b:
                E.setdefault((min(a, b), max(a, b)), []).append((i, j))
    return E


def greedy_sets(F, k, E):
    """偶奇の合わない偶数 k 組（部分の族）を、節が重ならないように順に取る"""
    used = set(); sets = []

    def take(idx):
        if len(set(idx)) == len(idx) and not (set(idx) & used):
            cls = [F[i] for i in idx]
            if is_even(cls) and odd_neg(cls):
                used.update(idx); sets.append(tuple(idx)); return True
        return False

    if k == 4:
        for d, ps in E.items():
            avail = [p for p in ps if p[0] not in used and p[1] not in used]
            for p, q in itertools.combinations(avail, 2):
                if p[0] in used or p[1] in used or q[0] in used or q[1] in used:
                    continue
                take(p + q)
        return sets
    adj = {}
    for (a, b) in E:
        adj.setdefault(a, set()).add(b); adj.setdefault(b, set()).add(a)

    def pick(d):
        for p in E[d]:
            if p[0] not in used and p[1] not in used:
                yield p
    if k == 6:
        for a in adj:
            for b in [b for b in adj[a] if b > a]:
                for c in [c for c in adj[b] if c > b and c in adj[a]]:
                    for p in pick((a, b)):
                        for q in pick((b, c)):
                            for r in pick((a, c)):
                                if take(p + q + r):
                                    break
                            else:
                                continue
                            break
                        else:
                            continue
                        break
        return sets
    if k == 8:
        key = lambda x, y: (min(x, y), max(x, y))
        for a in adj:
            for b in adj[a]:
                for c in adj[b]:
                    if c == a:
                        continue
                    for dd in adj[c]:
                        if dd in (a, b) or a not in adj[dd] or not (a < b and a < c and a < dd and b < dd):
                            continue
                        got = False
                        for p in pick(key(a, b)):
                            for q in pick(key(b, c)):
                                for r in pick(key(c, dd)):
                                    for s in pick(key(dd, a)):
                                        if take(p + q + r + s):
                                            got = True; break
                                    if got: break
                                if got: break
                            if got: break
        return sets
    raise ValueError(k)


def imbalance(F, n):
    d = np.zeros(n + 1, dtype=np.int64)
    for c in F:
        for l in c:
            d[abs(l)] += 1 if l > 0 else -1
    return int(np.abs(d).sum())


def M_phi(F, n):
    """FKO の M_Φ：節の中のリテラルの対の極性が異なれば +1/2、同じなら −1/2（ここでは 2 倍した整数の行列 2M を返す）"""
    M2 = np.zeros((n, n), dtype=np.int64)
    for c in F:
        for x, y in itertools.combinations(c, 2):
            i, j = abs(x) - 1, abs(y) - 1
            s = 1 if (x > 0) != (y > 0) else -1
            M2[i, j] += s; M2[j, i] += s
    return M2


def condition(F, n, k):
    E = pair_edges(F); sets = greedy_sets(F, k, E)
    I = imbalance(F, n); M2 = M_phi(F, n)
    lam = float(np.linalg.eigvalsh(M2.astype(float))[-1]) / 2
    lam_p = Fraction(math.ceil(lam * 1000 + 1), 1000)     # λ′ > λ（分母 1000）
    t = len(sets)
    holds = Fraction(t) > (I + lam_p * n) / 2
    return dict(t=t, I=I, lam=lam, lam_p=float(lam_p), holds=bool(holds), rhs=float((I + lam_p * n) / 2)), sets, M2, lam_p, I


def scan(k, ns):
    done = set()
    if os.path.exists(OUT):
        for l in open(OUT):
            r = json.loads(l); done.add((r['k'], r['n'], r['e'], r['seed']))
    with open(OUT, 'a') as f:
        for n in ns:
            e = float(os.environ.get('E0', '1.40'))
            while e <= 2.2 + 1e-9:
                res = []
                for seed in range(3):
                    if (k, n, round(e, 2), seed) in done:
                        continue
                    m = int(round(n ** e)); F = rand3(n, m, zlib.crc32(f'ub|{k}|{n}|{e:.2f}|{seed}'.encode()))
                    c, _, _, _, _ = condition(F, n, k)
                    rec = dict(k=k, n=n, e=round(e, 2), seed=seed, m=m, **c)
                    f.write(json.dumps(rec) + '\n'); f.flush(); os.fsync(f.fileno()); print(json.dumps(rec), flush=True)
                    res.append(c['holds'])
                hold = [json.loads(l)['holds'] for l in open(OUT) if json.loads(l)['k'] == k and json.loads(l)['n'] == n and json.loads(l)['e'] == round(e, 2)]
                if sum(hold) >= 2:
                    break
                e += 0.02


def bareiss_minors_positive(A):
    """整数の対称行列 A の首座小行列式が全て正か（Bareiss の分数を使わない消去）"""
    A = [[int(x) for x in row] for row in A]; n = len(A); prev = 1
    for k in range(n):
        if A[k][k] <= 0:
            return False, k
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return True, n


def ldlt(A):
    """有理数の LDLᵀ（A は整数の対称行列）"""
    n = len(A); L = [[Fraction(0)] * n for _ in range(n)]; D = [Fraction(0)] * n
    for j in range(n):
        s = Fraction(int(A[j][j])) - sum(L[j][r] * L[j][r] * D[r] for r in range(j))
        D[j] = s; L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            L[i][j] = (Fraction(int(A[i][j])) - sum(L[i][r] * L[j][r] * D[r] for r in range(j))) / D[j]
    return L, D


def checker(F, n, sets, lam_p, write_ldlt=False):
    """証拠の検査：(1) 各組が偶数・偶奇が合わない・互いに素、(2) λ′I − M_Φ が正定値、(3) t > (I + λ′n)/2。返り値 dict"""
    used = set(); ok_sets = True
    for E in sets:
        cls = [F[i] for i in E]
        ok_sets &= is_even(cls) and odd_neg(cls) and not (set(E) & used); used.update(E)
    I = imbalance(F, n); M2 = M_phi(F, n)
    den = lam_p.denominator
    A = (2 * lam_p.numerator * np.eye(n, dtype=object) * 1 - (M2.astype(object) * den))   # 2·den·(λ′I − M_Φ)
    pd, kfail = bareiss_minors_positive(A.tolist())
    ineq = Fraction(len(sets)) > (I + lam_p * n) / 2
    out = dict(sets_ok=bool(ok_sets), pd=pd, ineq=bool(ineq), accept=bool(ok_sets and pd and ineq))
    if write_ldlt and pd:
        L, D = ldlt(A.tolist())
        # A = L D Lᵀ の厳密な確認
        ok = all(sum(L[i][r] * D[r] * L[j][r] for r in range(min(i, j) + 1)) == int(A[i][j]) for i in range(n) for j in range(i + 1))
        out.update(ldlt_exact=ok, D_min=float(min(D)), max_den_bits=max(max(x.denominator.bit_length() for x in row) for row in L))
    return out


def check(k, n, e, seed):
    m = int(round(n ** e)); F = rand3(n, m, zlib.crc32(f'ub|{k}|{n}|{e:.2f}|{seed}'.encode()))
    c, sets, M2, lam_p, I = condition(F, n, k)
    print('証拠', json.dumps(c))
    r = checker(F, n, sets, lam_p, write_ldlt=(n <= 200)); print('検査器（正しい証拠）', r)
    lam_low = Fraction(math.floor(c['lam'] * 1000 - 50), 1000)
    print('壊した証明 1（λ′ を λ_max より下げる）', checker(F, n, sets, lam_low))
    bad = list(sets)
    for E in pair_edges(F).values():
        for p, q in itertools.combinations(E, 2):
            idx = p + q
            if len(set(idx)) == 4 and is_even([F[i] for i in idx]) and not odd_neg([F[i] for i in idx]):
                bad[0] = idx; break
        else:
            continue
        break
    print('壊した証明 2（組を 1 つ偶奇の合う組に替える）', checker(F, n, bad, lam_p))


if __name__ == '__main__':
    if sys.argv[1] == 'scan':
        scan(int(sys.argv[2]), [int(x) for x in sys.argv[3].split(',')])
    else:
        check(int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]))
