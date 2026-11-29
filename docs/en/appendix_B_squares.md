Author: avaava791.

*English translation (2026-11-29) of `docs/appendix_B_squares_ja.md` (sha256 2ed62eea…). The mathematics is unchanged. This is Appendix B referred to in Section "Assembly of Theorem 1" of the note (Corollaries C2 and C3, steps D7–D9). "The main text" means `note.tex`, except that theorem numbers of "the main text" in the original (Theorems 1 and 2 in (9)) are those of `statement_final.md` (= Theorems 1 and 5 of the note); the error matrix E of D8 is the R of the note; Lemma C, Lemma S and Corollary C2 are the statements of those names in the note, and "UB2-T" is Theorem 1 of the note. Translator's notes are marked [TN].*

*Symbols are aligned with `note.tex` as follows (the Japanese original uses the symbols in the right column):*

| here (= note.tex) | Japanese original | meaning |
|---|---|---|
| u ∈ ℤ_{≥0}ⁿ, K_u, P_u, T_a(u) | w, K_w, P_w, T_a(w) | the weights of Lemma C |
| v ∈ ℤⁿ, Sq(v) | u, Sq(u) | the signed vector of Corollary C2 (u = \|v\|) |
| r (columns), u_r, s_r, π_r, μ_r, w_r | k, u_k, s_k, π_k, μ_k, w_k | columns of round(KW) and of W in D8 |
| φ_r | v_k | unit eigenvectors in D8 (renamed to avoid a clash with v of Corollary C2) |
| λ′_A, M′ = λ′_A Id + A | λ′, M′ = λ′I + A | in D8 (the original already notes that its λ′ is the λ′_A = 2λ′ of the main text) |
| Id | I | the identity matrix |
| u^{(k)}, u′ | w_k, w′ | restricted weights in D9 (the induction index k of D9 is kept) |

# Appendix B: Corollaries C2, C3 and the size of Lemma C (D7–D9)

## 0. Common notation and system
- Variables: x_1, …, x_n and y_{ij} for all i < j (intended as x_ix_j). A **line** is an integer linear expression F = Σ_v c_v·v + c_0, meaning F ≥ 0. ‖F‖_∞ is the maximum absolute value of the variable coefficients and the constant, and ‖F‖_1 is the sum of their absolute values.
- **Axioms** (of F′, only the box and McCormick axioms are used here): x_i ≥ 0, 1 − x_i ≥ 0, x_i − y_{ij} ≥ 0 (m1), x_j − y_{ij} ≥ 0 (m2), y_{ij} − x_i − x_j + 1 ≥ 0 (m3), y_{ij} ≥ 0 (m0).
- **Rules**: (i) nonnegative integer combinations of earlier lines, (ii) division: from a line F all of whose variable coefficients are divisible by g > 0, the line with the coefficients divided by g and the constant replaced by ⌊c_0/g⌋. LemmaC.Derivable of Lean (lean/UB2T/LemmaC.lean) is exactly this system (three constructors: addition, nonnegative integer multiples, division).
- **Counting lines**: unless stated otherwise, "one application of rule (i) (with any number of premises) or one application of rule (ii) is one line" (one `pol` line of VeriPB, the usual count for CP). We note in each place that the order does not change when counting with at most two premises (close to the number of nodes of a Derivable tree in Lean).
- **Linearization**: to a polynomial p of degree at most 2, made multilinear by x_i² = x_i, associate the linear expression lin(p) obtained by replacing the monomial x_ix_j (i < j) by y_{ij}. This is a linear bijection between "multilinear polynomials of degree ≤ 2" and (left-hand sides of) lines. The axioms are exactly lin(ℓ_i) (i ∈ [n]) and lin(ℓ_iℓ_j) (i < j) (ℓ_i ∈ {x_i, 1 − x_i}): lin(x_i) = x_i, lin(1 − x_i) = 1 − x_i, lin(x_i(1 − x_j)) = x_i − y_{ij} (m1), lin((1 − x_i)x_j) = x_j − y_{ij} (m2), lin((1 − x_i)(1 − x_j)) = y_{ij} − x_i − x_j + 1 (m3), lin(x_ix_j) = y_{ij} (m0).
- σ_i := 2x_i − 1. The linearization of σ_iσ_j (i ≠ j) is ℓ_{ij} := lin((2x_i−1)(2x_j−1)) = 4y_{ij} − 2x_i − 2x_j + 1. σ_i² = 1.
- **Soundness**: derived lines hold at all 0/1 points with y_{ij} = x_ix_j (Lean: LemmaC.soundness).

- **Notation of Lemma C** (Lemma C of the main text; LemmaC.Kf, Pf, Tf in Lean): weights u ∈ ℤ_{≥0}ⁿ, s = Σ u_i, K_u := Σ u_ix_i, P_u := Σ_{i<j} u_iu_jy_{ij} + Σ_i C(u_i, 2)x_i, and for an integer a, T_a(u) := P_u − aK_u + C(a+1, 2) (C(a+1,2) = a(a+1)/2). Lemma C (Lean: LemmaC.lemmaC, n ≥ 1, all integers a): T_a(u) ≥ 0 is derivable.

---

## D7 (Corollary C2: squares)

### Claim
Let v ∈ ℤⁿ (with signs), s := Σ_i |v_i| and π := s mod 2. The line
　　Sq(v): lin((Σ_i v_iσ_i)²) − π ≥ 0
is CP-derivable from the box and McCormick axioms. The derivation is given in the following form:
- (i) With u := |v| (componentwise absolute value), derive the lines T_b(u) (1 ≤ b ≤ ⌊s/2⌋) of Lemma C (the construction of D9).
- (ii) **If s is odd**, Sq(|v|) = 8·T_{(s−1)/2}(u); **if s is even**, Sq(|v|) = 4·T_{s/2−1}(u) + 4·T_{s/2}(u) (when s = 2, T_0(u) = P_u is an expression with all coefficients nonnegative, hence a nonnegative combination of axioms). In both cases this is one nonnegative combination.
- (iii) With S := {i : v_i < 0}, applying the sign substitution Φ_S (defined below) to **every line** of the derivation of (i)(ii) gives a derivation of Sq(v) as it stands.

s ≤ 1 is trivial (if s = 0, it is 0 ≥ 0; if s = 1, (±σ_i)² = 1 so Sq(v) is 0 ≥ 0; both are the empty combination). Assume s ≥ 2 below.

### Proof
**(a) Identities.** Under multilinearization (x_i² = x_i), K_u² ≡ Σ_i u_i²x_i + 2Σ_{i<j} u_iu_jx_ix_j, so lin(K_u²) = 2P_u + K_u (indeed 2P_u + K_u = 2Σ_{i<j}u_iu_jy_{ij} + Σ_i(u_i² − u_i)x_i + Σ_i u_ix_i). Since Σ_i u_iσ_i = 2K_u − s,
　　lin((Σ u_iσ_i)²) = 4·lin(K_u²) − 4sK_u + s² = 8P_u − 4(s−1)K_u + s².
On the other hand 8T_a = 8P_u − 8aK_u + 4a(a+1).
- s odd, a = (s−1)/2: 8T_a = 8P_u − 4(s−1)K_u + (s−1)(s+1) = lin((Σu_iσ_i)²) − 1.
- s even, a = s/2 − 1: 4T_a + 4T_{a+1} = 8P_u − 4(2a+1)K_u + 2a(a+1) + 2(a+1)(a+2) = 8P_u − 4(s−1)K_u + 4(a+1)² = lin((Σu_iσ_i)²).
Hence the right-hand side of (ii) agrees (including the constant) with the left-hand side of Sq(|v|) (here u = |v|). The derivability of T_b(u) is Lemma C (construction and size in D9).

**(b) Definition of the substitution.** For S ⊆ [n] define the ring homomorphism ψ_S of the polynomial ring ℤ[x_1..x_n] by x_i ↦ 1 − x_i (i ∈ S), x_i ↦ x_i (i ∉ S). ψ_S is an involution, and since ψ_S(x_i² − x_i) = (1−x_i)² − (1−x_i) = x_i² − x_i it preserves the multilinearization ideal (x_i² − x_i)_i and maps the space of multilinear polynomials of degree ≤ 2 to itself. Define the substitution on lines by Φ_S(F) := lin(ψ_S(lin⁻¹(F))). Concretely, substitute into each variable of a line F the following linear expression:
　x_i ↦ 1 − x_i (i ∈ S), y_{ij} ↦ x_j − y_{ij} (i ∈ S, j ∉ S), y_{ij} ↦ x_i − y_{ij} (i ∉ S, j ∈ S), y_{ij} ↦ 1 − x_i − x_j + y_{ij} (i, j ∈ S), all others unchanged.
(The linearizations of (1 − x_i)x_j = x_j − x_ix_j etc. The case |S| = 1 is the same formula as UB2Flip.flip in Lean: the coefficient c of x_i becomes −c and c is added to the constant; a coefficient c of y_{ik} adds +c to x_k and becomes −c for y_{ik}. A general S is a composition of single substitutions, and single substitutions commute (since ψ_S is a composition of commuting substitutions).)

**(c) Φ_S preserves the rules.** Regard F as (the sequence c of variable coefficients, the constant c_0).
1. *Linear*: the substitution F ↦ F∘φ_S (φ_S is the integer linear substitution above) is ℤ-linear in the coefficients of F, so Φ_S(F + G) = Φ_S(F) + Φ_S(G) and Φ_S(mF) = mΦ_S(F) (m ≥ 0).
2. *Constants go only to constants*: in the table above the image of any variable may have a constant term, but the constant c_0 of F goes only into the constant of Φ_S(F), and each variable coefficient of Φ_S(F) is an integer combination, with coefficients ±1, of the **variable** coefficients of F. Hence if g divides all variable coefficients of F, it also divides all variable coefficients of Φ_S(F).
3. *Commutes with division*: suppose g > 0 divides all variable coefficients of F. Write F = g·F₀ + (0, r) with F₀ := div_g(F) (coefficients c/g, constant ⌊c_0/g⌋) and 0 ≤ r < g. By 1 and Φ_S((0, r)) = (0, r), Φ_S(F) = g·Φ_S(F₀) + (0, r), and Φ_S(F₀) has integer coefficients. Hence div_g(Φ_S(F)) = Φ_S(F₀) = Φ_S(div_g F) (⌊(g·c + r)/g⌋ = c).
4. *Axioms go to axioms*: the axioms are lin(ℓ_i) and lin(ℓ_iℓ_j) (ℓ ∈ {x, 1 − x}, §0). Φ_S(lin(p)) = lin(ψ_S(p)), and ψ_S exchanges x_i and 1 − x_i (i ∈ S) or keeps them (i ∉ S), so ψ_S(ℓ_i) is again a literal and ψ_S(ℓ_iℓ_j) = ψ_S(ℓ_i)ψ_S(ℓ_j) is again a product of literals (already multilinear). Hence Φ_S(axiom) is an axiom. The explicit correspondence (the exchange of the four McCormick inequalities):
   - i ∈ S, j ∉ S: box x_i ≥ 0 ↔ 1 − x_i ≥ 0, m1 ↔ m3, m2 ↔ m0 (e.g. Φ(x_i − y_{ij}) = (1 − x_i) − (x_j − y_{ij}) = y_{ij} − x_i − x_j + 1)
   - i ∉ S, j ∈ S: m1 ↔ m0, m2 ↔ m3
   - i, j ∈ S: m1 ↔ m2, m3 ↔ m0
   (The same as the table for re-assigning axioms in square_line of scripts/veripb/vc.py.)

From 1–4, by induction on the number of lines of a derivation: **if F is derivable then Φ_S(F) is derivable, and the derivation obtained by applying Φ_S has the same number of lines, the same combination coefficients and the same divisors as the original**.

**(d) It maps to the target line.** Φ_S∘lin = lin∘ψ_S holds for every polynomial of degree ≤ 2 (lin passes through multilinearization, and ψ_S preserves the multilinearization ideal). Since ψ_S(σ_i) = 1 − 2x_i = −σ_i (i ∈ S), ψ_S(Σ_i |v_i|σ_i) = Σ_i v_iσ_i (S = {v_i < 0}). Hence Φ_S(Sq(|v|)) = lin((Σv_iσ_i)²) − π = Sq(v). ∎

**Note**: Φ_S maps derivations to derivations because of 4 (axioms go to axioms). 1–3 hold for any integer linear substitution, but 4 does not hold in general (e.g. x_1 ↦ x_1 + x_2 − x_3 maps x_1 ≥ 0 to a line that is false at some 0/1 point). Therefore one cannot say in general that "CP derivations are closed under integer linear substitutions", and 4 must be checked for each substitution used.

### Number of CP lines and size of coefficients
- Lines: L_C(u, ⌊s/2⌋) + 1 (+ 2 when s = 2). L_C is the number of lines in the construction of Lemma C deriving all T_b(u) with 1 ≤ b ≤ ⌊s/2⌋ (shared as a DAG), and **by D9, L_C ≤ s³/6 + 3s²/2 + s/2 + 1 = O(s³)**. The substitution does not change the number of lines.
- Coefficients: only the factors 8 and 4 of (ii) and the expansion ‖Φ_S(F)‖_1 ≤ 4‖F‖_1 of the substitution (each term c·v splits into at most 4 terms ±c) multiply the bounds of D9. By D9 the derived lines (except the combinations before a division) have ‖·‖_1 = O(s²), and the combination lines before a division O(s⁴). Hence all lines of the derivation of Sq(v) have coefficients O(s²) (O(s⁴) before a division), O(log s) bits. Origin of the constants: 8 ((ii)), 4 (the ℓ¹ expansion of the substitution), 17/8 and 1/2 of D9 (below).
- The last line Sq(v) itself: with V := Σv_i [TN: written U in the original], lin((Σv_iσ_i)²) = 8Σ_{i<j}v_iv_jy_{ij} + Σ_i 4v_i(v_i − V)x_i + V². Since |8v_iv_j| ≤ 2s², |4v_i(v_i − V)| ≤ 4|v_i|(s − |v_i|) ≤ s² and V² ≤ s², ‖Sq(v)‖_∞ ≤ 2s².

### Correspondence with Lean and machine checks
- Derivability of T_b(u) in (a): **done in Lean** (LemmaC.lemmaC, lean/UB2T/LemmaCGen.lean). The identities of (a) (8T, 4T + 4T) are outside Lean (short polynomial identities; confirmed by the machine check below).
- (c) 1–3 (the substitution commutes with addition and integer multiples, preserves divisibility, commutes with division): in Lean for single substitutions (flip_add, flip_smul, flip_dvd, flip_divF in lean/UB2T/UB2Flip.lean). (c) 4 (axioms go to axioms) and the main theorem, by induction, that derivations go to derivations are outside Lean (the paper proof of this section). To put this in Lean, for each of the 6 constructors of Ax give a′ with flip i (axF a) = axF (a′) by case analysis (the table above), prove Derivable F → Derivable (flip i F) by induction on Derivable, and iterate flip over the elements of S.
- Machine check: for 36 signed weight vectors (s ≤ 18, n ≤ 6, including zero components) we built the derivation following the Lean construction (the construction of D9), applied Φ_S to **every line**, and checked "axiom → axiom", "combination → combination with the same coefficients" and "division → divisibility preserved and the rounding agrees", that the last line agrees with lin((Σv_iσ_i)²) − (s mod 2), and that it is valid at all 0/1 points. VeriPB accepted the derivations of squares by square_line (re-assignment of axioms) of scripts/veripb/vc.py.

---

## D8 (Corollary C3: approximate degree-2 SOS)

### Claim
Let A ∈ ℤ^{n×n} be a symmetric matrix (any diagonal; the A of UB2-T has zero diagonal), λ′_A = p/q (p, q integers, q ≥ 1) a rational with λ′_A ≥ λ_max(−A), and ε > 0. Let M′ := λ′_A Id + A (⪰ 0), μ_r its eigenvalues, μ_max := λ_max(M′), and take an integer K with
　　K ≥ max( 2n^{2.5}√μ_max / ε ,  n^{1.5}/√(2ε) )　　　(★)
Then CP derives from the box and McCormick axioms the line
　　Λ: K²q·lin(σᵀAσ) + C ≥ 0, C ∈ ℤ, C ≤ K²q(λ′_A n + ε)
(that is, at 0/1 points σᵀAσ ≥ −C/(K²q) ≥ −λ′_A n − ε). lin(σᵀAσ) := Σ_i A_ii + 2Σ_{i<j} A_ijℓ_{ij}. The number of lines of the derivation is
　　Σ_{r : s_r ≥ 2} ( L_C(s_r) + 1 ) + 1 ≤ n·( s̄³/6 + 3s̄²/2 + s̄/2 + 3 ) + 1, 　s_r ≤ K√(nμ_r) + n/2 ≤ s̄ := K√(nμ_max) + n/2,
that is, **O(n·(K√(nμ_max) + n)³)**. Taking K near equality in (★), in the range ε ≤ 4n²μ_max, K = Θ(n^{2.5}√μ_max/ε), s̄ = Θ(n³μ_max/ε), and **the number of lines is O(n^{10}μ_max³/ε³)**. The coefficients are poly(n, K, q, μ_max, ‖A‖_∞), with O(log(nKqμ_max‖A‖_∞)) bits. Since μ_max ≤ λ′_A + ‖A‖_op, the size is poly(n, ‖A‖, λ′_A, 1/ε) (poly(n, ‖A‖, 1/ε) if λ′_A ≤ λ_max(−A) + 1 is chosen).

### Proof
**(1) Decomposition.** M′ is real symmetric and positive semidefinite (since λ′_A ≥ λ_max(−A), the eigenvalues λ′_A + λ_i(A) of M′ are ≥ 0). By the spectral theorem M′ = Σ_r μ_rφ_rφ_rᵀ (φ_r orthonormal, μ_r ≥ 0). For W ∈ ℝ^{n×n} with columns w_r := √μ_r φ_r, WWᵀ = M′. The entries of W are in general irrational (treated in (6)) [TN: see also (8)].

**(2) Rounding.** u_{ir} := the integer nearest to K·W_{ir} (ties either way), U = (u_{ir}) ∈ ℤ^{n×n}, Δ := U/K − W. |Δ_{ir}| ≤ 1/(2K). For a column with μ_r = 0, w_r = 0, so u_r = 0 and the column of Δ is also 0.

**(3) The integer residual.** Ê := K²q·M′ − q·UUᵀ = K²(p Id + qA) − qΣ_r u_ru_rᵀ. This is an integer symmetric matrix (since K²qM′ = K²(p Id + qA) is integral). E := Ê/(K²q) = M′ − ŴŴᵀ, Ŵ := U/K.

**(4) The CP derivation.**
- For each column r with s_r := ‖u_r‖_1 ≥ 2, derive by D7 the line Sq(u_r): lin((u_r·σ)²) − π_r ≥ 0 (π_r = s_r mod 2). For columns with s_r ≤ 1, Sq(u_r) is 0 ≥ 0 (as an expression it is 0), so nothing is done.
- For each i < j with Ê_ij ≠ 0, obtain 1 + sgn(Ê_ij)ℓ_{ij} ≥ 0 as a combination of axioms: 1 + ℓ_{ij} = 4y_{ij} − 2x_i − 2x_j + 2 = 2·(m3) + 2·(m0), 1 − ℓ_{ij} = −4y_{ij} + 2x_i + 2x_j = 2·(m1) + 2·(m2).
- One final line: Λ := Σ_r q·Sq(u_r) + Σ_{i<j} 2|Ê_ij|·(1 + sgn(Ê_ij)ℓ_{ij}) (a nonnegative integer combination). (In the actual derivation, the combinations 2·(m·) of the pair terms can also be put into this final line.)

**(5) Computing Λ.** For a symmetric matrix B put lin(σᵀBσ) := tr B + 2Σ_{i<j}B_ijℓ_{ij}; this is linear in B, and lin((u·σ)²) = lin(σᵀuuᵀσ) (agreeing with the multilinearization σ_i² = 1). Hence
　Σ_r q·Sq(u_r) = lin(σᵀ(qUUᵀ)σ) − qΣ_rπ_r = lin(σᵀ(K²qM′)σ) − lin(σᵀÊσ) − qΣ_rπ_r,
　lin(σᵀ(K²qM′)σ) = K²q·lin(σᵀAσ) + K²p·n (the contribution of the λ′_A Id part of M′ is K²q·λ′_A·tr Id = K²pn).
Σ_{i<j} 2|Ê_ij|(1 + sgn(Ê_ij)ℓ_{ij}) = 2Σ_{i<j}|Ê_ij| + 2Σ_{i<j}Ê_ijℓ_{ij}, and −lin(σᵀÊσ) + 2Σ_{i<j}Ê_ijℓ_{ij} = −tr Ê. Altogether
　**Λ = K²q·lin(σᵀAσ) + C, C = K²pn − tr Ê + 2Σ_{i<j}|Ê_ij| − qΣ_rπ_r**.
C ≤ K²pn + Σ_{i,j}|Ê_ij| = K²q(λ′_A n + Σ_{i,j}|E_ij|). (This is the same expression as B_cert = C/(K²q) in cert of scripts/veripb/vc.py.)
Note: Σ_rπ_r includes the columns with s_r = 1 (for such a column Sq(u_r) is 0 as an expression, but both lin((u_r·σ)²) = 1 and π_r = 1 enter the sums above).

**(6) The error.** Since WWᵀ = M′, E = M′ − (W + Δ)(W + Δ)ᵀ = −(WΔᵀ + ΔWᵀ + ΔΔᵀ). Entrywise,
- Σ_{i,j}|(WΔᵀ)_ij| ≤ Σ_{i,j,r}|W_ir||Δ_jr| ≤ (n/(2K))·Σ_{i,r}|W_ir|. The same for ΔWᵀ.
- Σ_{i,j}|(ΔΔᵀ)_ij| ≤ Σ_{i,j,r}|Δ_ir||Δ_jr| ≤ n·n·n/(4K²) (at most n columns).
Hence **Σ_{i,j}|E_ij| ≤ (n/K)Σ_{i,r}|W_ir| + n³/(4K²)**. Moreover Σ_{i,r}|W_ir| = Σ_r √μ_r‖φ_r‖_1 ≤ √n·Σ_r√μ_r ≤ √n·n·√μ_max (‖φ_r‖_1 ≤ √n‖φ_r‖_2 = √n), so
　　**Σ_{i,j}|E_ij| ≤ n^{2.5}√μ_max/K + n³/(4K²)**.
By the first condition of (★) the first term is ≤ ε/2, and by the second the second term is ≤ n³/(4·n³/(2ε)) = ε/2. Hence Σ|E| ≤ ε and C ≤ K²q(λ′_A n + ε). By soundness at 0/1 points (the same argument as LemmaC.soundness), σᵀAσ ≥ −C/(K²q). ∎

**An example of K satisfying (★)** (the K of the main text is of the form of item 3 of (9), using √λ′_A and taken as a sum; the main text uses the bound of item 3 of (9), not this example): in UB2-T, Corollary C3 is used with ε := δ/d for λ′_A = 2λ′ [TN: λ′ here is the λ′ of D6 and of the note] (D6 of Appendix A). K = max(⌈4n^{2.5}√μ_max·d/δ⌉, ⌈√(n³d/(2δ))⌉) satisfies (★) (first term ≤ ε/4, second term ≤ ε/2, total ≤ 3ε/4). If K ≥ n^{0.5}/√μ_max, the second term is at most the first (necessary and sufficient: K ≥ n^{0.5}/(4√μ_max)). Conditions on the range: the first term of (★) dominates when ε ≤ 8n²μ_max, and the n/2 of s̄ is absorbed into K√(nμ_max) (K√(nμ_max) ≥ n/2) when ε ≤ 4n²μ_max. "The number of lines is O(n^{10}μ_max³(d/δ)³) when δ/d ≤ n²μ_max" falls within this range. The formula in the general case is O(n·(K√(nμ_max) + n)³) of the claim, and the difference from the form above appears only when δ/d > 8n²μ_max (the conclusion poly(n, d, 1/δ) does not change).

**(7) Size.** s_r = Σ_i|u_ir| ≤ Σ_i(K|W_ir| + 1/2) ≤ K√μ_r‖φ_r‖_1 + n/2 ≤ K√(nμ_r) + n/2. The number of lines of one square is L_C(s_r) + 1 ≤ s_r³/6 + 3s_r²/2 + s_r/2 + 3 by D7 (D9). There are at most n columns, and the combinations of the pair terms and the last line together make one line (O(n²) lines when counting with at most two premises).
Coefficients: the lines of the derivations of squares are O(s̄²) by D9 and D7 (O(s̄⁴) for the combinations before a division). The coefficients of the last combination are q and 2|Ê_ij| ≤ 2K²q|E_ij|, with |E_ij| ≤ |M′_ij| + |(ŴŴᵀ)_ij| ≤ μ_max + (√μ_max + √n/(2K))² = 2μ_max + √(nμ_max)/K + n/(4K²) (|M′_ij| ≤ √(M′_iiM′_jj) ≤ μ_max, the ℓ² norm of row i of Ŵ is ≤ √(M′_ii) + √n/(2K), and Cauchy–Schwarz). The coefficients of the last line Λ are at most |K²q·8A_ij|, K²q·4Σ_j|A_ij| and |C|. All are poly(n, K, q, μ_max, ‖A‖_∞).

**(8) When the eigenvectors are irrational (approximation suffices; precision and bit length).**
- *The existence claim needs no approximation*: UB2-T is a claim of existence of a CP refutation, and U in (2) is a definite integer matrix, the rounding of the real W. Only the integer u_r and the integer Ê appear in the CP derivation ((4)); irrational numbers do not enter the derivation. Moreover the correctness of (4)(5) (each line is formed by the rules and the last line is Λ) **holds for any integer matrix U**. That U is close to W is used only in the bound on C in (6).
- *When constructing it (for the claim that, given the witness, the derivation can be written out in polynomial time)*: as a general bound, for any real n×n′ matrix W̃ and U := round(KW̃), the same computation as (6) gives
　　Σ|E| ≤ Σ_{i,j}|(M′ − W̃W̃ᵀ)_ij| + (n/K)Σ_{i,r}|W̃_ir| + n²n′/(4K²)
  [TN: in this item the original writes the number of columns as r, the column (pivot) index as k and the rationals as r_k; here they are n′, r and ρ_r].
  Hence "an approximate decomposition with small residual" suffices. One way to guarantee it exactly in polynomial time: take the **rational LDLᵀ decomposition** of M′ (with diagonal pivoting; since M′ is positive semidefinite, D ≥ 0, the entries of L and D are ratios of principal minors with bit length poly(n, bit length of M′), computable in polynomial time by Bareiss elimination), and W := L·D^{1/2} (WWᵀ = M′ holds exactly). The only irrational numbers are the √D_r, so find by bisection rationals ρ_r with |ρ_r − √D_r| ≤ 1/(2K·max_i|L_ir|) (O(log(K·max|L|·D_r)) steps, polynomially many bits), W̃_ir := L_ir ρ_r, U := round(KW̃). Then |U/K − W| ≤ 1/K, and repeating (6) with τ := 1/K gives Σ|E| ≤ 2nτΣ|W| + n³τ² ≤ 2n·n√(tr M′)/K + n³/K² (Σ_{i,r}|W_ir| ≤ √(n·n)·‖W‖_F = n√(tr M′) holds for any W with WWᵀ = M′). Since tr M′ ≤ nμ_max, taking K twice (★) (K ≥ 4n^{2.5}√μ_max/ε and K ≥ n^{1.5}√(2/ε)) gives Σ|E| ≤ ε. However, with this decomposition the ℓ² norms of the columns are bounded only by ‖w_r‖_2² ≤ tr M′, and the sum of s_r ≤ K√n‖w_r‖_2 + n/2 gives Σ_r s_r³ ≤ 4K³n^{1.5}(tr M′)^{1.5} + n⁴/2 (by ‖·‖_3 ≤ ‖·‖_2 and (a+b)³ ≤ 4(a³+b³)), worse by at most a factor √n than n·s̄³ of the spectral decomposition. Polynomiality does not change. (Note: in this construction |U/K − W| ≤ 1/K, so |u_ir| ≤ K|W_ir| + 1, and the added term in the column bound is n instead of n/2. Only lower-order terms change; polynomiality does not change.)
- *The practical way*: build U from a floating-point spectral decomposition, compute Ê and C exactly in integers, and check C ≤ K²q(λ′_A n + ε) **a posteriori** (this is what cert in vc.py does; floating-point errors appear only in the value of C and do not affect the correctness of the derivation).
- Bit length of λ′_A: λ′_A can be taken by the construction λ′ := ⌈λD⌉/D (D := ⌈2dn/δ⌉) of D6 of Appendix A [TN: λ′_A = 2λ′], so q ≤ D = O(1 + dn/δ), with O(log(2 + dn/δ)) bits.


**(9) Improvements of the bound (the first inequality of item 2 and item 3 are used in the size formulas of Theorems 1 and 2 of the main text [TN: Theorems 1 and 5 of note.tex]; item 1 and the O-expression in the second half of item 2 (which uses the K of item 1) are not used).**
1. *Operator norm* (not used in the main text): with δ_j the j-th row of Δ, Σ_i|(WΔᵀ)_ij| = ‖Wδ_j‖_1 ≤ √n‖W‖_op‖δ_j‖_2 ≤ √n·√μ_max·√n/(2K). Hence Σ|E| ≤ **n²√μ_max/K** + n³/(4K²), and K = Θ(n²√μ_max/ε) suffices.
2. *Sum of the sizes of the squares*: Σ_r s_r³ ≤ 4K³n^{1.5}(tr M′)^{1.5} + n⁴/2 of (8) also holds for the spectral decomposition. The A of UB2-T has tr A = 0, so tr M′ = nλ′_A. Together with item 1, the number of lines of the squares is O(K³n³λ′_A^{1.5} + n⁴) = O(n⁹μ_max^{1.5}λ′_A^{1.5}/ε³ + n⁴), and using only μ_max ≤ nλ′_A, **O(n^{10.5}λ′_A³/ε³ + n⁴)**. Putting only the upper bound μ_max = O(λn) into the bound of (7) gives O(n^{13}λ³(d/δ)³) (n^{10}/γ³ in the γ-form), and assuming μ_max = Θ(λ) (not proved) gives O(n^{10}λ³(d/δ)³) (n⁷/γ³); but this bound gives **O(n^{10.5}λ³(d/δ)³) without assuming μ_max = Θ(λ)** (n^{7.5}/γ³ in the γ-form), and O(n⁹λ³(d/δ)³) (n⁶/γ³) if μ_max = Θ(λ). The conclusion "polynomial" of the theorem does not change.
3. *The form used in the main text* (the λ′ (≥ λ_max(−A)) in the notation of D8 corresponds to λ′_A = 2λ′ of the main text; in the original only this item is written in the notation of the main text [TN: in this translation D8 is written with λ′_A throughout]): from ‖w_r‖_2² = μ_r and Σ_rμ_r = tr M′ = nλ′_A, Σ_rμ_r^{3/2} ≤ √μ_max·Σ_rμ_r = √μ_max·nλ′_A. The error is Σ|E| ≤ n^{2.5}√λ′_A/K + n³/(4K²), obtained by putting Σ_{i,r}|W_ir| ≤ n√(tr M′) of (8) into the inequality of (6). Hence Σ_r s_r³ ≤ 4K³n^{1.5}Σ_rμ_r^{3/2} + n⁴/2 ≤ 4K³n^{2.5}λ′_A√μ_max + n⁴/2, and the number of lines of the squares is ≤ 6K³n^{2.5}λ′_A√μ_max + n⁴ (L_C(s) + 1 ≤ 1.5s³ for s ≥ 2). Take K = ⌈4n^{2.5}√λ′_A·d/δ⌉ + ⌈√(n³d/(2δ))⌉ (the main text uses this error bound instead of (★); this K uses √λ′_A, so it does not necessarily satisfy (★)). For random formulas, ‖M_Φ‖_op = O(√β) (Lemma D10′) gives λ′_A = O(√β) and μ_max = λ′_A − 2λ_min(M_Φ) = O(√β), and the squares take O(n⁷).
   **Caveat**: the inequalities of items 1 and 2 themselves hold, but to use them in this form one must add conditions: (i) the range ε ≤ 8nμ_max (not needed for the explicit formula of item 3), (ii) a choice with λ′ = O(λ) (in the main text λ ≤ λ′ ≤ λ + min(1, δ/(2dn))), (iii) the lower-order terms (stated explicitly as n⁴ and O(tk + m + n²) in the formulas of the main text).

### Number of CP lines and size of coefficients (summary)
- Lines: Σ_r (L_C(s_r) + 1) + 1 ≤ n(s̄³/6 + 3s̄²/2 + s̄/2 + 3) + 1, s̄ = K√(nμ_max) + n/2. The constant 1/6 comes from the number of roundings ≤ s³/12 in D9 (2 lines each). With K = Θ(n^{2.5}√μ_max/ε), O(n^{10}μ_max³/ε³) (ε ≤ 4n²μ_max).
- Coefficients: derived lines O(s̄²), combinations before a division O(s̄⁴), coefficients of the last combination O(K²qμ_max + Kq√(nμ_max) + qn), coefficients of Λ O(K²q·n‖A‖_∞ + |C|). Bit length O(log(nKqμ_max‖A‖_∞)). With the choices of UB2-T (d ≤ poly(n), δ ≥ n^{−c₀}, q = O(dn/δ)), O(log n).

### Correspondence with Lean and machine checks
- Lean: **none** (Corollary C3 is outside Lean. The squares of D7 and the integer matrix identity (5) are the parts that could be put into Lean. The real-number bound (6) remains outside Lean.)
- Machine check: in 18 cases, the A of random clauses with n = 5–7 (6 instances) × K = 2, 3, 5, we built U and Ê from a floating-point spectral decomposition, **actually assembled the last line from the derivations of D7 (the Lean construction + substitution) and the pair terms, and checked that it agrees with K²q·lin(σᵀAσ) + C (the C of (5))**, that C/(K²q) ≤ λ′_A n + Σ|E| ≤ (n/K)Σ|W| + n³/(4K²) ≤ n^{2.5}√μ_max/K + n³/(4K²) [TN: the original writes "λ′n" here, with the λ′ of D8], and that σᵀAσ ≥ −C/(K²q) for all σ ∈ {±1}ⁿ. For n = 50–400 (m = n^{1.5}) and K = 8, 32 we also checked that the error bounds of (6) and (8) and s_r ≤ K√(nμ_r) + n/2 hold. Numerically Σ|E|·K/(n²√μ_max) = 0.22–0.23, nearly constant; the n^{2.5} bound of (6) is looser than the actual error by about √n, and the n² bound of (9)-1 fits the actual growth better.
- VeriPB: VeriPB accepted part2 of scripts/veripb/vc.py (n ≤ 16).

---

## D9 (size of Lemma C)

### Claim
Let u ∈ ℤ_{≥0}ⁿ, s := Σ_i u_i ≥ 1, N := #{i : u_i > 0} ≤ s, and a ≥ 1 an integer. Writing out the Lean construction (the induction of lemmaC_restrict + lemmaC_step in lean/UB2T/LemmaCGen.lean, with lemmaS_rounds of LemmaCS.lean at each step) as a derivation sharing equal lines (a DAG), for a derivation of all T_b(u) with 1 ≤ b ≤ a:
- (a) the total number of roundings of Lemma S ("combination + division") is R ≤ Σ_k m_kc_k²/4 ≤ **s³/12** (m_k, c_k below);
- (b) the number of lines is L_C(u, a) ≤ 2R + 3Na + a + 1 ≤ s³/6 + 3Na + a + 1. For the a = ⌊s/2⌋ used in Corollary C2, **L_C ≤ s³/6 + 3s²/2 + s/2 + 1 = O(s³)**. Counting with at most two premises, it is also ≤ 3R + 2 + a + a(N² + 4N) + s(N² + 2)/2 ≤ 5s³/4 + O(s²);
- (c) coefficients (for a ≤ s/2): **derived lines** (all lines except the combination lines immediately before a division) have ‖·‖_∞ ≤ s² and ‖·‖_1 ≤ 17s²/8 + O(s). **Combination lines immediately before a division** have ‖·‖_∞ ≤ s⁴/2 and ‖·‖_1 ≤ 17s⁴/16 + O(s³). (For a ≤ s, these are of order 2s², 4s² and s⁴, 2s⁴ respectively.)
- (d) in this construction the s⁴ of (c) cannot be dropped: for u = (h, h) (s = 2h ≥ 4) the coefficient (h² + C(h, 2))·h² = (3/32)s⁴ − O(s³) appears in the line immediately before a division (this is a statement about this construction, not a lower bound required by every CP derivation).
All bit lengths are O(log s).

### Construction (unfolding the Lean proof into lines)
Order the variables with positive weight in the order of the Lean induction (the insertion order of Finset.induction_on; any order works) as i_1, …, i_N; let u^{(k)} be the weights restricted to the first k of them (0 elsewhere), S_k := the sum of u^{(k)}, m_k := u_{i_k}, s′ := S_{k−1} (S_N = s).
- **Stage 0**: 1 ≥ 0 (the sum of x_{i_1} ≥ 0 and 1 − x_{i_1} ≥ 0, 1 line) and T_b(0) = C(b+1, 2) ≥ 0 (its C(b+1,2)-fold multiple, b = 1..a, a lines).
- **Stage k** (add the variable i = i_k with weight m = m_k; u′ := u^{(k−1)}, u := u^{(k)}). For each 1 ≤ b ≤ a put G := T_b(u), β := bm, α := ms′ + C(m, 2) − bm, and:
  1. h1 := T_b(u′) + C(m,2)·[x_i ≥ 0] + Σ_{j<k} m·u_{i_j}·[y_{i i_j} ≥ 0] (1 line). **h1 = G + βx_i** (hN in Lean: the coefficient of x_i is (C(m,2) − bm) + bm = C(m,2), the coefficient of y_{ij} is m·u_j, the rest is the same).
  2. H := T_{b−m}(u′) + Σ_{j<k} m·u_{i_j}·(the m3 line for i, i_j) (1 line. When b − m ≤ 0, T_{b−m}(u′) is an expression with all coefficients nonnegative, so the nonnegative combination of axioms is put into the same line = derivable_Tf_of_nonpos in Lean). **H = G + α(1 − x_i)** (hH1, hH2 in Lean: the coefficient of x_j is C(u_j,2) − (b−m)u_j − m·u_j = C(u_j,2) − b·u_j, the coefficient of x_i is −ms′ = (C(m,2) − bm) − α, and the constant C(b−m+1, 2) + ms′ = C(b+1,2) + α follows from C(b−m+1,2) = C(b+1,2) + C(m,2) − bm).
  3. If α < 0, G = H + |α|·(1 − x_i) (1 line). If α ≥ 0, Lemma S: when β ≤ α, fix H and, in the order c = β, β−1, …, 1, form (c − 1 + α)·(G + cx_i) + H = (c + α)·(G + (c−1)x_i) + α (1 line) and divide by c + α (1 line; the variable coefficients are divisible by c + α, and the remainder α < c + α disappears in the rounding down). When α < β, fix h1 and symmetrically form (d − 1 + β)·(G + d(1−x_i)) + h1 = (d + β)(G + (d−1)(1−x_i)) + β for d = α, …, 1. **min(α, β) roundings, 2 lines each** (the same formulas as round_lo, round_hi, rounds_lo, rounds_hi in Lean).
The number of roundings min(α, β) is at most α + β ≤ m·S_k ≤ ms, so O(ms) lines for each (k, b). Stage k uses only T_b(u′) and T_{b−m}(u′) (when b − m ≥ 1), both within the range 1 ≤ · ≤ a, so it suffices to build all b = 1..a at each stage (shared as a DAG).

### Proof
**(a) Number of roundings.** When α ≥ 0, min(β, α) = m·min(b, c − b) with c := s′ + (m − 1)/2 (α = m(c − b)). For c ∈ ½ℤ_{≥0},
　　Σ_{b ≥ 1} min(b, c − b)^+ ≤ c²/4:
writing c = 2h + ρ (h an integer, ρ ∈ {0, ½, 1, 3/2}) and summing directly by cases, the sums are h², h² + h/2, h² + h, h² + 3h/2 + 1/2 respectively, and the differences from c²/4 are 0, 1/16, 1/4, 1/16. Hence the roundings of stage k are at most m_kc_k²/4 (the restriction b ≤ a does not increase the upper bound). c_k ≤ s′ + m_k/2 is the midpoint of the interval [S_{k−1}, S_k] (of length m_k), and the average of the convex function t² over an interval is at least its value at the midpoint, so m_kc_k² ≤ ∫_{S_{k−1}}^{S_k} t² dt. Summing, Σ_k m_kc_k² ≤ ∫_0^s t² dt = s³/3, and **R ≤ s³/12**.

**(b) Number of lines.** Stage 0 has a + 1 lines; for each (k, b) (N·a pairs), at most 3 lines besides the roundings of 1, 2, 3; and the roundings take 2R lines. Hence L_C ≤ 2R + 3Na + a + 1 ≤ s³/6 + 3Na + a + 1. Counting with at most two premises: counting a combination of r premises as r lines, h1 has k + 1 premises, H has (k − 1) + 1 (when b − m ≤ 0, at most (k−1) + C(k−1, 2) + 1 from expanding T_{b−m}(u′); there are at most m_k such b at stage k), the line of 3 with α < 0 has 2, and a rounding is 3 lines. The sum is ≤ 3R + 2 + a + Σ_k a(2k + 3) + Σ_k m_k(k² − k + 2)/2 ≤ 3R + 2 + a + a(N² + 4N) + s(N² + 2)/2.

**(c) Coefficients.** For G = T_b(u) with 1 ≤ b ≤ a ≤ s/2: the coefficients of y are u_iu_j ≤ s²/4, the coefficients of x are |C(u_i,2) − bu_i| ≤ max(u_i²/2, b·u_i) ≤ s²/2, and the constant is C(b+1,2) ≤ s²/8 + s/4. Hence ‖G‖_∞ ≤ s²/2 + O(1) and ‖G‖_1 ≤ Σ_{i<j}u_iu_j + Σ_i(C(u_i,2) + b·u_i) + C(b+1,2) = (s² − s)/2 + bs + C(b+1,2) ≤ 9s²/8 + O(s).
A derived line is one of T_b(u^{(k)}), h1 = G + βx_i, H = G + α(1 − x_i), the intermediate forms G + cx_i (0 ≤ c ≤ β), G + d(1 − x_i) (0 ≤ d ≤ α) of the roundings, or the constant lines of stage 0, and its deviation from G is at most max(β, |α|) in each of the coefficient of x_i and the constant. Here, if α ≥ 0, α + β = ms′ + C(m,2) ≤ (m + s′)²/2 ≤ s²/2 ((m+s′)²/2 − ms′ − m(m−1)/2 = (s′² + m)/2 ≥ 0); if α < 0, |α| ≤ bm; and β = bm ≤ as ≤ s²/2. Hence **derived lines have ‖·‖_∞ ≤ s² and ‖·‖_1 ≤ 9s²/8 + 2·s²/2 + O(s) = 17s²/8 + O(s)**.
A line immediately before a division is (c − 1 + α)·(G + cx_i) + H (or the symmetric form), a nonnegative combination of two derived lines with coefficient sum c + α ≤ α + β ≤ s²/2. Hence **‖·‖_∞ ≤ (s²/2)·s² = s⁴/2 and ‖·‖_1 ≤ (s²/2)(17s²/8) + O(s³) = 17s⁴/16 + O(s³)**. In the general case a ≤ s, ‖G‖_∞ ≤ s², ‖G‖_1 ≤ 2s², deviation ≤ s², and the same computation gives derived lines ≤ 2s² (4s² in ℓ¹) and lines before a division ≤ s⁴ (2s⁴ in ℓ¹).

**(d) An example from below.** u = (h, h), h ≥ 2. At stage 2 (m = h, s′ = h) with b = 1: β = h and α = h² + C(h,2) − h ≥ 1, so a rounding occurs, and the coefficient of y_{12} in the line immediately before the first rounding ((β − 1 + α)h1 + H if β ≤ α, otherwise (α − 1 + β)H + h1) is (α + β)·h² = (h² + C(h,2))h² = (3h⁴ − h³)/2 = (3/32)s⁴ − s³/16. ∎

**Origin of the constants (summary)**: 1/12 comes from the sum of the "tents" of the roundings per stage ≤ c²/4 and ∫t² = s³/3; the 1/6 of the number of lines from one rounding = 2 lines (s³/12 if combination and division are counted as one CG step). The 1/2 of the coefficients comes from α + β ≤ s²/2 (the upper limit of the divisor of Lemma S), and 17/8 from ‖T_b‖_1 ≤ 9s²/8 (b ≤ s/2) and the deviation of Lemma S.

### Note: how to read the coefficients
- "Coefficients of derived lines O(s²)" refers to the lines between steps when a combination + division is regarded as one step (Round in Lean). When CP lines are counted separately as "combination" and "division" (`pol` of VeriPB, the Derivable tree of Lean), the combination line immediately before a division is itself a line of the derivation, and its coefficients can be Θ(s⁴) (the upper bound s⁴/2 of (c) and the example (3/32)s⁴ of (d)).
- Bit length: O(log s). In UB2-T, s = O(n³μ_max d/δ), so O(log(nμ_max d/δ)) (D8).

### Note: another construction (scripts/veripb/clique_cp_vp.py)
- The construction of scripts/veripb/clique_cp_vp.py differs from the Lean construction in two points: (i) in the case a < m, it uses P′ ≥ 0, K′ ≥ 0 etc. instead of T_{a−m}(S′) and takes α = ms′ [TN: m is the weight being added (m_k above), written u in the original; S′, K′, P′ refer to the previous stage]; (ii) at each stage it builds all T_a with 0 ≤ a ≤ S_k, and T_a(S′) with a > s′ is built as T_{s′}(S′) + (a − s′)(s′ − K′) + C(a − s′ + 1, 2) (the constants agree since C(a+1,2) − C(s′+1,2) − (a − s′)s′ = C(a − s′ + 1, 2) ≥ 0).
- For this construction too, the same argument gives s³/12 + Σ_k m_k²·min(m_k/2, s′_k) = O(s³) roundings. If all weights are 1, this approaches s³/12. Counting the roundings of this construction with the same formula as (a), for all-one weights (s = 3–45) the count agreed with the number of division lines appearing in the VeriPB check.
- That the ln–ln slope of the number of lines at small s is less than 3 (1.9–2.8) is consistent with O(s³): the local slope of a line count ≈ αs³ + βs² (β > 0) is (3αs³ + 2βs²)/(αs³ + βs²) < 3, approaching 3 as s → ∞.
- That the slope is especially small (1.9) for "one large weight" (s − 4, 1, 1, 1, 1) is due to (i): at the stage adding the large weight first, s′ = 0, so α = ms′ = 0 and no rounding occurs, and each of the remaining 4 stages with weight 1 takes O(s²). **In the Lean construction this family is also Θ(s³)** (12,431 roundings at s = 60, 0.058s³; about 4 times the other construction). This is because the Lean treatment of a < m (T_{b−m} as a nonnegative expression, α = ms′ + C(m,2) − bm) gives α = C(m,2) − bm > 0 even at a stage with s′ = 0, so roundings are needed. Therefore the number of lines of this other construction is not that of the Lean construction, but the upper bound O(s³) holds for both constructions.

### Correspondence with Lean and machine checks
- Lean: derivability is **done in Lean** (LemmaC.lemmaC; lemmaS_rounds includes the number of roundings min(α, β) in the Lean statement). The bounds on lines and coefficients (this section) are outside Lean. To put them in Lean, one would define a version of Derivable indexed by "size" (an inductive predicate carrying upper bounds on lines and coefficients) and add up the lines in each case of lemmaC_step (to handle the sharing of the DAG, the T_b for b = 1..a must be carried together in one induction; lemmaC_restrict in Lean carries "all a", so a version restricted to the range 1..a would be needed).
- Machine check: we built the Lean construction (a = ⌊s/2⌋) by the rules (combinations with nonnegative integers, divisions with divisibility checked) in 23 cases: all ones (s ≤ 32), random (s ≤ 40), a large weight (first, last; s ≤ 40), two equal weights (s ≤ 40). We checked that each line agrees with the Lean formula (h1 = G + βx_i, H = G + α(1 − x_i), the intermediate forms of the roundings, finally T_b(u)), that the number of roundings of the formula in (a) agrees with the actual number in the derivation, and that R ≤ s³/12, L_C ≤ 2R + 3Na + a + 1, the upper bound for counting with two premises, and the four coefficient bounds of (c) all hold. Measured ratios: lines/s³ = 0.115–0.19 (s ≥ 16), roundings/s³ → 1/16 (all ones, two weights), derived lines ‖·‖_∞/s² ≤ 0.46 and ‖·‖_1/s² ≤ 1.19, lines before a division ‖·‖_∞/s⁴ ≤ 0.19 and ‖·‖_1/s⁴ ≤ 0.38. The example of (d) is at least the value from below for s = 4–40 (0.094s⁴ at s = 40).
- VeriPB: VeriPB accepted the derivations by the construction of scripts/veripb/clique_cp_vp.py (the other construction above) (21 cases).
