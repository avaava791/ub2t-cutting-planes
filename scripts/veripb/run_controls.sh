#!/bin/bash
# 負の対照：組を 1 つ多く数えた目標（CONTROL=t）と、結合の前の行から 0 ≥ 1 を主張（CONTROL=ref）。どちらも VeriPB が棄却するはず
set -e; cd "$(dirname "$0")"
for C in t ref; do for cfg in "4 2 2 0 4" "8 6 5 0 4"; do CONTROL=$C python3 q3_planted.py $cfg; done; done
