#!/bin/bash
# 植え込みの式（n = 3〜8）の CP 反駁を作り、VeriPB に 0 ≥ 1 まで受理させる。結果は q3.jsonl（1 行 1 例）
# 引数：n、かたまりの数、ランダムな節の数、乱数の種、K（論文の §5 の 6 例）
set -e; cd "$(dirname "$0")"
for cfg in "3 1 0 0 4" "4 2 2 0 4" "5 3 3 0 4" "6 4 4 0 4" "7 5 4 0 4" "8 6 5 0 4"; do python3 q3_planted.py $cfg; done
