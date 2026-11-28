"""q3_planted.py : 植え込みの式（8 通りの符号のかたまり＋ランダムな節）で、vc.py の部品 1・2 に
最後の 1 行（2K²q·部品1 + 部品2）を足し、VeriPB に 0 ≥ 1（conclusion UNSAT）まで受理させる。
著者：avaava791。
かたまり：相異なる 3 変数の組ごとに 8 通りの符号の節を全て入れる（A と I に 0 を足す）。小さい n でも (H2′) が成り立つ。
偶数組は、かたまりの中の「否定の数の偶奇が違う 2 節」の対（各変数が 2 回、否定の数が奇数）。d = 1（組は互いに素）。
環境変数 CONTROL=t（組を 1 つ多く数えた目標）・CONTROL=ref（結合の前の行から 0 ≥ 1 を主張）で負の対照を作る（VeriPB は棄却するはず）。
使い方：python q3_planted.py <n> <ブロックの数> <ランダムな節の数> <seed> <K>"""
import sys, os, json, time, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))   # vc.py などは同じフォルダ
import vc
from vc import Line, add
H = os.path.dirname(os.path.abspath(__file__))


def planted(n, nb, r, seed):
    rng = random.Random(seed)
    triples = list(itertools.combinations(range(1, n + 1), 3)); rng.shuffle(triples)
    F, sets = [], []
    for tr in triples[:nb]:
        base = len(F)
        for signs in itertools.product((1, -1), repeat=3):
            F.append([s * v for s, v in zip(signs, tr)])
        ev = [base + i for i in range(8) if sum(F[base + i][j] < 0 for j in range(3)) % 2 == 0]
        od = [base + i for i in range(8) if sum(F[base + i][j] < 0 for j in range(3)) % 2 == 1]
        sets += [[a, b] for a, b in zip(ev, od)]          # 4 対、互いに素
    have = {tuple(sorted(c)) for c in F}
    r = min(r, 8 * len(triples) - len(have))     # n = 3 では全ての節がかたまりに入っていて、足せるランダムな節が無い
    while r > 0:
        vs = rng.sample(range(1, n + 1), 3); c = sorted(v if rng.random() < .5 else -v for v in vs)
        if tuple(c) in have: continue
        have.add(tuple(c)); F.append(c); r -= 1
    return F, sets


if __name__ == '__main__':
    n, nb, r, seed, K = map(int, sys.argv[1:6])
    F, sets = planted(n, nb, r, seed)
    t0 = time.time()
    model, f1, ex1, info = vc.part1(n, F, sets); n1 = len(vc.cc.LOG)
    A = vc.A_matrix(n, F)
    if not A.any():      # A = 0（かたまりだけ）：Q の線形化は 0 なので部品 1 だけで I − 2t ≥ 0
        c = dict(Bcert=0.0, U=[]); checks2 = []; fin = f1
    else:
        f2, ex2, sqchecks, c = vc.part2(model, A, K); checks2 = [(ex2, f2.ref)] + sqchecks
        q = c['q']
        fin = add((2 * K * K * q, f1), (1, f2))          # 2K²q(I − Q − 2t) + K²q(2Q + B) = K²q(2I − 4t + B)
    gap = info['I'] + float(c['Bcert']) / 2 - 2 * info['t']
    # 導いた行 f1・f2 は目標の行より強い（変数が残る）ことがあるので、VeriPB が ia で受理した目標の行 ex1・ex2 を
    # 制約の番号で pol で結合する：2K²q·ex1 + ex2 = K²q(2I − 4t + B)（変数は消える）
    CTL = os.environ.get('CONTROL', '')
    if CTL == 't': ex1 = Line(ex1.c, ex1.k - 2)      # 負の対照：組を 1 つ多く数えた目標（ia で棄却されるはず）
    checks = [(ex1, f1.ref)] + checks2
    if A.any():
        M1 = 2 * K * K * c['q']; tgt = vc.add_lines([Line({v: M1 * a for v, a in ex1.c.items()}, M1 * ex1.k), ex2])   # 記録しない計算だけ
    else:
        M1 = 1; tgt = ex1
    contra = (not {v: a for v, a in tgt.c.items() if a}) and tgt.k < 0
    opb = os.path.join(vc.WORK, f'q3_{n}_{nb}_{r}_{seed}_{K}.opb'); prf = opb + '.pbp'
    nv = max(model.vid.values()); base = len(model.rows) + len(vc.cc.LOG)
    with open(opb, 'w') as f:
        f.write(f'* #variable= {nv} #constraint= {len(model.rows)} #equal= 0 intsize= 12\n' + '\n'.join(model.opb(L) for L in model.rows) + '\n')
    with open(prf, 'w') as f:
        f.write(f'pseudo-Boolean proof version 2.0\nf {len(model.rows)}\n' + '\n'.join(vc.cc.LOG) + '\n')
        for L, ref in checks: f.write(f'ia {model.opb(L)} {ref}\n')
        i1 = base + 1; i2 = base + 2
        if A.any(): f.write(f'pol {i1} {M1} * {i2} +\n'); last = base + len(checks) + 1
        else: last = i1
        if CTL == 'ref': last = i1                       # 負の対照：結合の前の行から 0 ≥ 1 を主張
        if contra or CTL == 'ref': f.write(f'ia >= 1 ; {last}\n')
        f.write(f'output NONE\nconclusion {"UNSAT" if (contra or CTL) else "NONE"}\nend pseudo-Boolean proof\n')
    concl = 'UNSAT' if contra else 'NONE'
    tv = time.time(); rr = vc.subprocess.run([vc.VP, opb, prf], capture_output=True, text=True, timeout=7200)
    acc = 'Verification succeeded.' in rr.stdout + rr.stderr; vs = round(time.time() - tv, 1); size = os.path.getsize(prf)
    tail = '' if acc else (rr.stdout + rr.stderr)[-300:]
    if acc:
        for pth in (opb, prf): os.remove(pth)
    fin = tgt
    rec = dict(control=CTL, n=n, blocks=nb, rand=r, seed=seed, m=len(F), K=K, I=info['I'], t=info['t'], Bcert=float(c['Bcert']), gap=gap,
               final_vars=len({v: a for v, a in fin.c.items() if a}), final_const=fin.k, contradiction=contra, conclusion=concl, accepted=acc,
               part1_lines=n1, total_lines=len(vc.cc.LOG) + len(checks) + (1 if A.any() else 0) + (1 if contra else 0), n_squares=len(c['U']), derive_sec=round(time.time() - t0, 1), vp_sec=vs, proof_bytes=size, tail=tail)
    open(os.path.join(H, 'q3.jsonl'), 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec))
