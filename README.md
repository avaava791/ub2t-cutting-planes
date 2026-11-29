# Cutting-planes refutations of random 3-CNF at density n^0.4 with product extension variables

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24641585.svg)](https://doi.org/10.5281/zenodo.24641585)

A note on proof size in cutting planes (CP) for random 3-CNF.

**Result.** Let F′ be a 3-CNF F extended by the AND y_ij = x_i x_j of every pair of
variables and the AND τ_C of the three variables of every clause, each defined by its
McCormick inequalities.

- *Theorem 1 (deterministic).* If F carries a Feige–Kim–Ofek type witness with slack δ > 0
  and overlap d, then F′ has a CP refutation with a number of lines bounded by an explicit
  polynomial in n, d and 1/δ.
- *Theorem 2 (random 3-CNF).* For a sufficiently large constant c, a random 3-CNF with
  m = c·n^1.4 clauses has, with probability 1 − o(1), a CP refutation over F′ with O(n^7)
  lines and O(log n)-bit coefficients.

The square inequalities needed for the spectral part are derived inside CP by Lemma C, an
O(s³)-line derivation of the Boros–Hammer inequalities from the McCormick axioms.

## What this is not

- **This is not an algorithm.** It is an upper bound on proof size in one proof system.
  The witness is not known to be findable in polynomial time at this density.
- **It says nothing about P versus NP** (nor about NP versus coNP).
- It says nothing about CP on F itself (without the extension variables).
- No novelty claim is made; see Section 2 of the note for related work.

## Contents

- `note.tex`, `note.pdf`: the note (English). Build: `tectonic note.tex`
- `docs/en/` (English translations) and `docs/` (the originals, in Japanese). They contain
  the statement, the proof of Lemma D10′ and Appendices A and B; the mathematics of the
  translations is unchanged and the symbols follow `note.tex`.
  - `statement_final.md` (`statement_final_ja.md`): the statement of Theorem 1, Lemma D10′
    and Theorem 2, with the list of dependencies
  - `lemma_D10prime.md` (`lemma_D10prime_ja.md`): full proof of the probabilistic part
    (Lemma D10′)
  - `appendix_A_U5_chain.md`, `appendix_B_squares.md` (`appendix_A_U5_chain_ja.md`,
    `appendix_B_squares_ja.md`): detailed proofs of the deterministic part (Appendices A
    and B of the note)
- `lean/`: a standalone Lean 4 + Mathlib project (library `UB2T`, 10 files)
  - Lemma S (`LemmaC.lemmaS`, `LemmaC.lemmaS_rounds`), Lemma C (`LemmaC.lemmaC`),
    soundness (`LemmaC.soundness`), the clause identities (`UB1.id_t`, `UB1.id_z`,
    `UB1.id_w`, `UB2Ident.id_zLQ`) and the parity rounding (`UB1.U2_int`, `UB1.U2_round`)
  - Build: `cd lean && lake exe cache get && lake build`;
    axioms: `lake env lean PrintAxioms.lean`
  - Toolchain: `leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1`
  - No `sorry`, no `axiom` declarations, no `native_decide`.
    Axioms: `propext`, `Classical.choice`, `Quot.sound`
  - Only derivability is formalized. Line counts, coefficient sizes, Corollaries C2–C3,
    the assembly of Theorem 1 and the probabilistic part are proved on paper.
- `scripts/veripb/`: end-to-end check on small planted formulas
  - `run_planted.sh`: builds CP refutations over F′ for six planted formulas
    (n = 3, …, 8) and has VeriPB accept them down to 0 ≥ 1
  - `run_controls.sh`: negative controls (a miscounted witness, a wrong final reference);
    VeriPB must reject them
  - Requirements: Python 3 with NumPy and SciPy; VeriPB 2
    (https://gitlab.com/MIAOresearch/software/VeriPB, branch `version2`,
    commit b0d55dc, 2.1.0.post134). Set `VERIPB=/path/to/veripb` if it is not on `PATH`.
  - These are small-instance checks of the construction, not of the random-3-CNF statement.

## Dependencies on the literature

The probabilistic part uses only Lemma B.6 of Feige–Kim–Ofek (FOCS 2006, proved in their
Appendix B) and Corollary 3.12 of Bandeira–van Handel (Ann. Probab. 44 (2016)). It does not
use Lemma 3.3, the Talagrand step of Corollary 3.5 or Section 3.1 of Feige–Kim–Ofek.
See the remark "dependencies" in Section 1 of the note.

## Use of AI

The arguments, code and this note were developed with Claude (Anthropic): a chat model for
the theory and Claude Code for computations and Lean. Each proof was checked by a separate
model instance that had not seen its construction. Some of the final rewording (for example
the presentation of the spectral step and the remarks on the Chvátal rank) was checked only
by a read-through. Derivations were machine-checked with VeriPB on small instances, and
Lemmas S and C are formalized in Lean. **No human expert has refereed this note.**

## Author

avaava791 (independent).

## License

- Note and documents (`note.tex`, `note.pdf`, `docs/`): CC BY 4.0
- Lean code (`lean/`) and scripts (`scripts/`): Apache License 2.0 (`LICENSE`)

## Citation

See `CITATION.cff`. Archived on Zenodo: this version (v0.2.0), DOI [10.5281/zenodo.24641585](https://doi.org/10.5281/zenodo.24641585); all versions, DOI [10.5281/zenodo.24631671](https://doi.org/10.5281/zenodo.24631671) (v0.1.0: [10.5281/zenodo.24631672](https://doi.org/10.5281/zenodo.24631672)).
