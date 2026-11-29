Author: avaava791.

*English translation (2026-11-29) of `docs/appendix_A_U5_chain_ja.md` (sha256 68dafca9…). The mathematics is unchanged; symbols follow `note.tex`. This is Appendix A referred to in Section "Assembly of Theorem 1" of the note (steps D1, D3–D6). "The main text" means `note.tex`; Lemma S and Lemma C are the lemmas of that name in the note, and Corollaries C2, C3 are in Appendix B (`appendix_B_squares.md`, D7, D8). MT = [MT11], FKO = [FKO06] in the bibliography of the note. The identity matrix is written Id as in the note (the Japanese text writes I for it in D5 and D6, where I also denotes the imbalance). Translator's notes are marked [TN].*

# Appendix A: proofs of the U5 chain (D1, D3–D6)

## §0 Notation and conventions (common to all parts)

**The formula F**: variables x_1, …, x_n and m clauses. Each clause C has three distinct variables v_1 < v_2 < v_3 (inside a clause they are also written a < b < d [TN: in the note, i₁ < i₂ < i₃]) and signs s_{C,i} ∈ {±1} (+1 is positive). The clauses are pairwise distinct (what D1–D6 actually use is only "the three variables of a clause are distinct". The model of MT Definition 2.2 draws from the 2³·C(n,3) clauses, so this always holds in the model).

**Literal values are 0/1**: ℓ_{C,i} := x_{v_i} (positive), 1 − x_{v_i} (negative). This is different from a ±1-valued ℓ; the ±1 value is written σ_{C,i} := 2ℓ_{C,i} − 1. The ±1 value of a variable is σ_v := 2x_v − 1, and σ_{C,i} = s_{C,i}·σ_{v_i}.

**Variables of F′**: x_v (n of them), y_uv for every pair u < v (meaning x_u ∧ x_v), and τ_C for each clause C (meaning the AND of the three variables of the clause; defined as y_ab ∧ x_d).
[Notational remark] In scripts/veripb/vc.py the triple variable is written t, but here it is written **τ_C**. t_C is the number of true literals of the clause (the linear expression below), and t is used for the number of sets in the family (FKO's notation).

**Axioms of F′** (all are integer linear expressions of the form "≥ 0"):
- (B) box: for every variable v (x, y, τ), v ≥ 0 and 1 − v ≥ 0
- (M) McCormick (for each pair u < v): x_u − y_uv ≥ 0, x_v − y_uv ≥ 0, y_uv − x_u − x_v + 1 ≥ 0
- (T) definition of the triple (for each clause C): y_ab − τ_C ≥ 0, x_d − τ_C ≥ 0, τ_C − y_ab − x_d + 1 ≥ 0
- (C) clause: t_C − 1 ≥ 0, where t_C := ℓ_{C,1} + ℓ_{C,2} + ℓ_{C,3} (a linear expression in x)
(The CNF clauses of the AND definitions, turned into 0/1 inequalities, are exactly (M) and (T). y ≥ 0, y ≤ 1 etc. are in (B).)

**Rules of CP**: (i) axioms, (ii) nonnegative integer combinations of earlier lines (the constant 1 ≥ 0 can be used as the sum of x_1 ≥ 0 and 1 − x_1 ≥ 0; hence adding a nonnegative integer constant is also a combination), (iii) division: if all variable coefficients of Σ_v c_v v + k ≥ 0 are divisible by g > 0, derive Σ_v (c_v/g) v + ⌊k/g⌋ ≥ 0 (the same as "divide Σ c_v v ≥ −k by g and round the right-hand side up"). A refutation derives a line whose variable coefficients are all 0 and whose constant is negative (equivalent to 0 ≥ 1).
**Counting lines**: one combination (ii) (with r terms) counts as one line. In the convention where only additions of two terms count as one line, a combination of r terms is r − 1 lines. For each part we give the O-bound in both conventions.

**Linearization**: for a clause C, a multilinear polynomial p in x_a, x_b, x_d is mapped to a linear expression lin_C(p): 1 ↦ 1, x_u ↦ x_u, x_u x_v ↦ y_uv, x_a x_b x_d ↦ τ_C. lin_C is linear and injective, since it sends the monomials to distinct variables. y_uv is a variable common to all clauses, so the same y_uv appears in sums over several clauses (if another clause has the same three variables, τ may be placed per clause; making it common does not change the argument below).
Since the three variables of a clause are distinct, the products ℓ_iℓ_j and ℓ_1ℓ_2ℓ_3 of literals of the same clause contain no x², and are multilinear polynomials as they stand.

**Per-clause quantities** (polynomials are written in ℓ; substitute ℓ = x or 1 − x and apply lin_C to obtain linear expressions):
- e₁ := ℓ_1 + ℓ_2 + ℓ_3 (= t_C), e₂ := Σ_{i<j} ℓ_iℓ_j, e₃ := ℓ_1ℓ_2ℓ_3
- **z_C := lin_C(e₂ − 3e₃)**, **w_C := lin_C(e₃)**, **[t_C = 0] := lin_C((1 − ℓ_1)(1 − ℓ_2)(1 − ℓ_3)) = lin_C(1 − e₁ + e₂ − e₃)**
- L_C := lin_C(σ_1 + σ_2 + σ_3), Q_C := lin_C(Σ_{i<j} σ_iσ_j) (of degree at most 2, so they do not contain τ)
These are the same definitions as in step 1 of Theorem U5 (z_C = e₂ − 3e₃, w_C = e₃), in part1 of vc.py (z, t0 = Π(1 − ℓ)), and as e2, e3, z, w, t0 in UB1.lean of the Lean formalization.

**0/1 points**: for ξ ∈ {0,1}^n let X(ξ) be: x = ξ, y_uv = ξ_uξ_v, τ_C = ξ_aξ_bξ_d. The 0/1 vectors satisfying (B)(M)(T) are exactly these. Evaluating lin_C(p) at X(ξ) gives p(ξ) (it holds monomial by monomial). Hence, by id_z and id_w of UB1.lean, at 0/1 points z_C = [t_C = 2], w_C = [t_C = 3], and [t_C = 0] is literally the indicator function.

**Lemma U (uniqueness of the multilinear representation)**: if a multilinear polynomial p in k variables vanishes at every point of {0,1}^k, then p is the zero polynomial.
Proof: induction on k. p = p₀ + x_k p₁ (p₀, p₁ multilinear in x_1..x_{k−1}). x_k = 0 shows that p₀ vanishes on {0,1}^{k−1}, and x_k = 1 that p₀ + p₁ vanishes, so p₁ vanishes too. By the induction hypothesis p₀ = p₁ = 0. k = 0 is trivial. ∎
Corollary: identities of multilinear polynomials in the three variables of a clause follow from agreement at 8 points (the form decided by `decide` in Lean), and applying lin_C gives identities of linear expressions.

**D2 (done in Lean; the form used here)**: t_C − 1 − z_C − 2w_C = −[t_C = 0] (as linear expressions). As polynomials, e₁ − 1 − (e₂ − 3e₃) − 2e₃ = −(1 − e₁ + e₂ − e₃) holds by direct expansion (UB1.id_t is the 8-point version; Lemma U gives the same conclusion). From this, **t_C − 1 − 2w_C = z_C − [t_C = 0]** (used in D3).

---

## D1 (U5 step 1): local facts

### Claim
Fix a clause C (three distinct variables, any of the 8 sign patterns). From the **local axioms** on the seven variables X = (x_a, x_b, x_d, y_ab, y_ad, y_bd, τ_C) of the clause, namely (B) (7 variables), (M) (the 3 pairs of the clause), (T)_C, and (C)_C, CP derives the following four lines:
- (1) z_C ≥ 0, (2) w_C ≥ 0, (3) −[t_C = 0] ≥ 0, (4) [t_C = 0] ≥ 0.
Only (3) uses (C)_C. Writing ‖g‖ for the sum of the absolute values of the variable coefficients of the target and M := ‖g‖ + 1, each line can be derived with **8 leaf lines (without division) + 7 applications of Lemma S (each with M rounds of "combination + division" = 2M lines) + 1 constant line**. Over the 8 sign patterns ‖g‖ ≤ 12 (M ≤ 13), so **at most 14M + 9 ≤ 191 lines per line, 4 lines per clause, O(1)** (also O(1) when counting additions of two terms, since a leaf combination has at most 12 terms [TN: the original says 12 here and "at most 18 terms" under "Number of lines" below; both are translated as they stand, and either bound gives O(1)]). O(m) over all clauses. The absolute values of the coefficients of the lines are also O(M²) = O(1).

### Proof
Let the target be g = Σ_{k=1}^{7} c_k X_k + c₀ (integer coefficients). For ξ = (ξ_a, ξ_b, ξ_d) ∈ {0,1}³ put
- p_ξ := (ξ_a, ξ_b, ξ_d, ξ_aξ_b, ξ_aξ_d, ξ_bξ_d, ξ_aξ_bξ_d) (the local 0/1 point)
- s_v^ξ := x_v (if ξ_v = 0), 1 − x_v (if ξ_v = 1). Both are axioms of (B). S_ξ := s_a^ξ + s_b^ξ + s_d^ξ.

**Step 1 (values at 0/1 points).** By the remark on 0/1 points in §0, g(p_ξ) is the value of the polynomial itself: (1) is [t = 2] ∈ {0,1}, (2) is [t = 3], (4) is [t = 0], and (3) is −[t = 0]. Hence g(p_ξ) ≥ 0 for all ξ, except for one point in case (3): at the point ξ* where all three literals are false (ξ*_v = 1 ⇔ the sign of v is negative), g(p_{ξ*}) = −1.

**Step 2 (Lemma D1-a: a first-order bound on the deviation).** For each ξ and each coordinate k, nonnegative integer combinations of (B)(M)(T) give
　(X_k − p_{ξ,k}) + A_k ≥ 0, 　(p_{ξ,k} − X_k) + B_k ≥ 0,
where A_k, B_k are sums of distinct elements (0 to 3 of them) of s_a^ξ, s_b^ξ, s_d^ξ. Explicitly (the equalities below are identities of linear expressions):

| Coordinate | Case | p | How to write (X − p) + A | How to write (p − X) + B |
|---|---|---|---|---|
| x_v | ξ_v = 0 | 0 | x_v = (B), A = 0 | −x_v + s_v = 0 (the empty combination), B = s_v |
| x_v | ξ_v = 1 | 1 | (x_v − 1) + s_v = 0, A = s_v | 1 − x_v = (B), B = 0 |
| y_uv | ξ_w = 0 (one w ∈ {u, v}) | 0 | y_uv = (B), A = 0 | −y_uv + s_w = x_w − y_uv = (M), B = s_w |
| y_uv | ξ_u = ξ_v = 1 | 1 | (y_uv − 1) + s_u + s_v = y_uv − x_u − x_v + 1 = (M) | 1 − y_uv = (B), B = 0 |
| τ | ξ_w = 0 (w ∈ {a, b}) | 0 | τ = (B), A = 0 | −τ + s_w = (y_ab − τ) + (x_w − y_ab) = (T) + (M), B = s_w |
| τ | ξ_a = ξ_b = 1, ξ_d = 0 | 0 | τ = (B), A = 0 | −τ + s_d = x_d − τ = (T), B = s_d |
| τ | ξ_a = ξ_b = ξ_d = 1 | 1 | (τ − 1) + s_a + s_b + s_d = (τ − y_ab − x_d + 1) + (y_ab − x_a − x_b + 1) = (T) + (M) | 1 − τ = (B), B = 0 |

(This is the precise content of "the McCormick polytope is integral once x is fixed": the face {S_ξ = 0} is the single point p_ξ, and moreover the deviation from the face is bounded by a linear expression in S_ξ with coefficient 1.)

**Step 3 (Lemma D1-b: the leaves).** For each ξ, the line **g + M·S_ξ ≥ 0** is a nonnegative integer combination of the local axioms (for ξ* in case (3), also of (C)_C) plus a nonnegative integer constant, and can be written as **one line without division**.
Proof: since g is linear, g = g(p_ξ) + Σ_k c_k (X_k − p_{ξ,k}). If c_k > 0 write c_k(X_k − p_k) = c_k[(X_k − p_k) + A_k] − c_kA_k; if c_k < 0 write |c_k|[(p_k − X_k) + B_k] − |c_k|B_k. Rearranging,
　g + Σ_v μ_v s_v^ξ = g(p_ξ) + (the sum of the nonnegative combinations of step 2),
where μ_v := Σ_k |c_k|·[s_v occurs in A_k (c_k > 0) or in B_k (c_k < 0)]. s_v occurs at most once in each A_k, B_k, so μ_v ≤ ‖g‖.
- If g(p_ξ) ≥ 0: add Σ_v (M − μ_v) s_v^ξ (a nonnegative multiple of (B)) to both sides, and add the constant g(p_ξ) ≥ 0 as a multiple of 1 ≥ 0; this gives g + M S_ξ ≥ 0.
- For ξ* in case (3) (g(p_ξ*) = −1): at ξ* all literals are false, so as linear expressions ℓ_{C,i} = s_{v_i}^{ξ*} (a false positive literal ⇒ ξ_v = 0 ⇒ ℓ = x_v = s_v; a false negative literal ⇒ ξ_v = 1 ⇒ ℓ = 1 − x_v = s_v). Hence (C)_C is exactly S_{ξ*} − 1 ≥ 0. Since M − 1 = ‖g‖ ≥ μ_v, as above g + (M − 1)S_{ξ*} = −1 + (a nonnegative combination); adding S_{ξ*} to both sides, g + M S_{ξ*} = (a nonnegative combination) + (S_{ξ*} − 1) = (a nonnegative combination) + (C)_C. ∎

**Step 4 (closing the case split: Lemma S).** Lemma S (Lemma S of the main text; Lean: LemmaC.lemmaS, lemmaS_rounds, lean/UB2T/LemmaCS.lean): for an integer-coefficient A, from A + αx ≥ 0 and A + β(1 − x) ≥ 0 (α, β ≥ 1) form
　(α + β − 1)(A + αx) + (A + β(1 − x)) = (α + β)(A + (α − 1)x) + β
and divide by α + β (all variable coefficients are divisible, and the constant is ⌊((α+β)A₀ + β)/(α+β)⌋ = A₀ since 0 < β < α + β) to obtain A + (α − 1)x ≥ 0. Repeating this α times gives A ≥ 0 (2α lines).
Application: the leaf with ξ_d = 0 is g + M(s_a + s_b) + M·x_d ≥ 0 and the leaf with ξ_d = 1 is g + M(s_a + s_b) + M(1 − x_d) ≥ 0, so for each (ξ_a, ξ_b) apply Lemma S with A := g + M(s_a^ξ + s_b^ξ) and α = β = M to get A ≥ 0 (4 times). Similarly twice on x_b and once on x_a. Finally g ≥ 0. ∎

**Number of lines**: 8 leaf lines (each with at most 18 terms: at most two for each of the 7 coordinates, three s_v, one clause and one constant), 1 constant line, and 7 applications of Lemma S × 2M lines. Since M ≤ 13, at most 191 lines for one target (the measured maximum, including the lines writing out the axioms, is 211 lines).

### Supplement: rounding is really needed (LP combinations alone do not suffice)
The LP relaxation P of the local axioms (the polytope of (B)(M)(T)(C) on 7 variables) is not integral. Examining the points of P on the grid {0, ½, 1}^7, in **28 of the 32 cases** (8 sign patterns × 4 targets) there is a point where the target is negative on P (checked mechanically). For example, for the all-positive clause:
- [t = 0] = 1 − x_a − x_b − x_d + y_ab + y_ad + y_bd − τ equals −½ at x = (½, ½, ½), y = 0, τ = 0 (this point is a vertex of P: the three inequalities y ≥ 0, the three inequalities y ≥ x_u + x_v − 1 and τ ≥ 0 are tight, and these 7 are linearly independent)
- z = y_ab + y_ad + y_bd − 3τ equals −1 at x = (½, ½, ½), y_ab = ½, y_ad = y_bd = 0, τ = ½
The only cases obtainable from the LP alone are the 4 that coincide with axioms (w = τ for the all-positive clause, w = y_ab − τ when the third literal is negative, [t = 0] = τ for the all-negative clause, [t = 0] = y_ab − τ when only the third literal is positive). Therefore **D1 over F′ does not follow from LP combinations alone and essentially uses the division of Lemma S (the case split)**. The counterexample points of the 28 cases can be taken with x = (½, ½, ½) and extend to points of the LP relaxation of the whole F′ for any F. Hence "step 1 does not follow from LP combinations" holds as a statement about the whole F′.
**Note D1-1 (how step 1 is derived)**: the derivation "z ≥ 0 and w ≥ 0 follow as sums of indicator functions of points of the three variables (products of Sherali–Adams degree 3)" is correct in the system SA₃+Sq₂+CG, which has the SA₃ products (e.g. the linearization of x_a x_b(1 − x_d) ≥ 0) as axioms. In F′ these products are not axioms, so turning that derivation into CP over F′ would require the general fact (existence only) that "SA products have CP derivations of size f(d)". This appendix does not use that fact; it derives step 1 directly from the axioms of F′ by the case split of D1 (the division of Lemma S) and nonnegative combinations at the leaves, with an explicit O(1) number of lines per clause.

### Number of CP lines (O-notation)
O(1) per clause (14M + 9 lines, M ≤ 13), O(m) in total. Coefficients O(1).

### Correspondence with Lean and machine checks
- **Lean**: Lemma S (step 4) is proved as LemmaC.lemmaS, lemmaS_rounds (lean/UB2T/LemmaCS.lean) (standard axioms). However, these are theorems over the system with only x and the pair variables (the variable type Var n has no τ), so case splits involving τ are not literally covered. The proof of Lemma S does not depend on the kind of variables, so it holds on paper, but what Lean covers is only the part with x and pairs. Steps 2 and 3 (the certificates of the leaves) are outside Lean. The form in which the 8 cases are decided by the checker of LemmaCCert also cannot be written directly, **since the variable type Var n of LemmaCCert has only x and pairs and no τ** (Var would have to be extended to x, pairs and triples). The values at 0/1 points in step 1 are UB1.id_z, id_w (and the definition of t0).
- **Machine check**: in all 32 cases (8 sign patterns × 4 targets) we built the derivation exactly as in the construction above (leaves as in the table of step 2, M = ‖g‖ + 1, Lemma S), checked every line (axiom, nonnegative integer combination, division with divisibility) in exact integer arithmetic, and confirmed that the last line equals the target (all 32 cases hold; the maximum of ‖g‖ is 12 (z for the all-negative clause), and the number of lines for one target is 46–211).
- **VeriPB**: prove_local in scripts/veripb/vc.py uses the same case split, solves the leaves by LP (M = 2(‖g‖ + |c₀|) + 8), multiplies the rationals by an integer and recovers by division. VeriPB accepted it (n ≤ 20). Enlarging M only adds the s_v of (B) to the leaves, so by step 3 the LP of a leaf is always solvable.
- **Note D1-2 (why the LPs of the leaves are solvable)**: "the McCormick polytope becomes integral once x is fixed, so the LPs of the leaves are always solvable" is not a sufficient reason. That the face is a single integral point does not by itself give g + M S_ξ ≥ 0 on all of P (= solvability of the LP) (it is false for small M). What is needed is the first-order deviation bound of step 2 (Lemmas D1-a, D1-b; M ≥ ‖g‖ + 1 suffices), or a vertex argument "if S_ξ > 0 at a vertex of P, take M large".

---

## D3 (U5 step 3): rounding per set

### Definitions
For a collection E of clauses of F (a set of distinct clauses), occ_v(E) := the number of occurrences of the variable v in E (regardless of sign), pos_v(E), neg_v(E) := the numbers of positive and negative occurrences, N_E := Σ_v neg_v(E) (the total number of occurrences of negative literals).
- **Even set** (FKO Definition 1.2, MT Definition 4.1): occ_v(E) is even for all v
- **Inconsistent even set** ("inconsistent" in MT Definition 4.2): an even set with N_E odd
- Note: in an even set 3|E| = Σ_v occ_v(E) is even, so **|E| is even**. Hence "N_E ≢ |E| (mod 2)" and "N_E is odd" are the same condition
- Note: following MT Definition 4.1, a set may also be a multiset of clauses. In that case occ_v(E), N_E and the overlap d_C of D4 are counted with multiplicity (the proof does not change)

### Claim
Let E be an inconsistent even set. From the lines z_C ≥ 0, −[t_C = 0] ≥ 0, [t_C = 0] ≥ 0 (C ∈ E) of D1, CP derives **Σ_{C∈E} z_C − 1 ≥ 0** in **4 lines including one division** (the total number of terms of the combinations is at most 3|E| + 2).

### Proof
**(a) The line to be divided.** The line R₁ := Σ_{C∈E} (z_C ≥ 0) + Σ_{C∈E} (−[t_C = 0] ≥ 0) (one combination). By the form t_C − 1 − 2w_C = z_C − [t_C = 0] of D2 in §0, the linear expression of R₁ equals
　**Σ_{C∈E} (t_C − 1 − 2w_C)**
(an identity of linear expressions; that is, the sum of z ≥ 0 and Π(1 − ℓ) ≤ 0).

**(b) Even coefficients and an odd constant.** Look at the coefficients of each part.
- Σ_{C∈E} t_C = Σ_{C∈E} Σ_i ℓ_{C,i}. A positive literal adds x_v and a negative literal adds 1 − x_v, so Σ_E t_C = Σ_v (pos_v(E) − neg_v(E)) x_v + N_E. **Since E is an even set**, pos_v − neg_v ≡ pos_v + neg_v = occ_v(E) ≡ 0 (mod 2), i.e. all coefficients of x are even.
- 2w_C is twice the integer linear expression w_C, so all its coefficients (of x, y, τ) are even. Its constant is 2·const(w_C), with const(w_C) = Π_i const(ℓ_{C,i}) = [all three literals of C are negative]. y and τ appear only in w_C.
- The constant −|E|.
Hence R₁ = 2R + κ (R an integer linear expression), κ := N_E − |E| − 2W⁻_E (W⁻_E := the number of all-negative clauses in E). **By the parity condition**, κ ≡ N_E − |E| ≡ N_E ≡ 1 (mod 2) (|E| is even). That is, **all variable coefficients are even and the constant is odd**.
(The constant is N_E − |E| minus the even number 2W⁻_E. If ℓ is read as a ±1 value, w_C = lin((1 + σ_1)(1 + σ_2)(1 + σ_3))/8 and the expression is off by a factor 8, so this argument reads ℓ as 0/1.)

**(c) Divide by 2 and round up.** All variable coefficients of 2R + κ ≥ 0 are divisible by 2, so division gives R + ⌊κ/2⌋ ≥ 0, and since κ is odd ⌊κ/2⌋ = (κ − 1)/2 (line R₂). Doubling (a combination, line R₃): 2R + κ − 1 ≥ 0, i.e. **Σ_{C∈E}(t_C − 1 − 2w_C) − 1 ≥ 0**. The gain from the division is exactly 1 in the constant.

**(d) Adding the reverse clause equalities.** R₄ := R₃ + Σ_{C∈E} ([t_C = 0] ≥ 0). Its linear expression is Σ_E (t_C − 1 − 2w_C + [t_C = 0]) − 1 = Σ_E z_C − 1 (again D2). Hence **Σ_{C∈E} z_C ≥ 1**. ∎

**Where evenness and parity enter (summary)**: even set ⇒ the x coefficients in (b) are even (the coefficients of y and τ come only from 2w_C, so they are even regardless of the condition on the set). Parity (N_E odd) ⇒ the constant κ of (b) is odd ⇒ the rounding up in (c) gains 1. If N_E is even, κ is even too and the division yields nothing (R₃ = R₁). If E is not an even set, odd x coefficients remain and one cannot divide by 2.

**Soundness check (semantically)**: at a 0/1 point satisfying F, each clause has t_C ∈ {1, 2, 3} and t_C − 1 − 2w_C = z_C ∈ {0, 1}. Σ_E t_C ≡ N_E (mod 2) (the x coefficients are even), so Σ_E t_C is odd, |E| is even, hence Σ_E (t_C − 1 − 2w_C) is odd and, being nonnegative, ≥ 1. (c) is the CP form of this argument.

### Number of CP lines (O-notation)
4 lines per set (R₁: 2|E| terms, R₂: division, R₃: 1 term, R₄: |E| + 1 terms). Counting additions of two terms, at most 3|E| + 1 lines. In either case **O(|E|) = O(k)**. **O(tk)** for the t sets of the family (tk ≤ dm). The absolute values of the coefficients are at most 3 per clause containing v for x_v (1 from t_C, 2 from 2w_C), so 3·occ_v(E) ≤ 3|E|, and at most 2|E| for y and τ; O(k).

### Correspondence with Lean and machine checks
- **Lean**: the integer part of (c) corresponds to UB1.U2_round (h : E − N ≤ 2R, Odd(E − N) ⇒ E − N + 1 ≤ 2R), reading "E − N" as −κ = |E| − N_E + 2W⁻_E (odd). U2_int is a statement about the value combining (c) and (d). However, both are **statements about values at points (integers)**; the division rule of CP itself (divisibility of the coefficients of linear expressions) is outside Lean. D2 is UB1.id_t (8 points) + Lemma U.
- **Machine check**: for all even sets (|E| ≤ 6), 4342 in number, of random small F (n = 4–7, m = 4–12, 200 formulas) we checked that |E| is even, that the expression of R₁ agrees with both Σ_E(t − 1 − 2w) and Σ_E z + Σ_E(−[t = 0]), that all variable coefficients are even, that the constant = N_E − |E| − 2W⁻_E and that the parity of the constant = the parity of N_E; and for the 2196 inconsistent ones that the result of (c)(d) agrees exactly with Σ_E z − 1.
- **VeriPB**: part1 of scripts/veripb/vc.py produces the same 4 lines (Σz + Σ(−[t = 0]), divide by 2, double + Σ[t = 0]), and VeriPB accepted them.

---

## D4 (U5 step 4): overlap

### Claim
Let 𝓔 = (E_1, …, E_t) be a family (a sequence; the same set may appear twice) of inconsistent even sets, let the overlap of a clause C be d_C := #{j : C ∈ E_j}, and let d be a positive integer with d ≥ max_C d_C ("every clause appears in at most d sets" of MT Definition 4.4). From the lines of D1 and D3, CP derives
　**d·Σ_{C∈F} z_C − t ≥ 0** (that is, t ≤ d·Σ_C z_C)
in one combination (at most t + m terms).

### Proof
Adding all lines Σ_{C∈E_j} z_C − 1 ≥ 0 (j = 1..t) of D3, the linear expression is Σ_j Σ_{C∈E_j} z_C − t = Σ_{C∈F} d_C z_C − t. Adding (d − d_C) times (≥ 0) the line z_C ≥ 0 of D1 for all clauses C gives Σ_C d·z_C − t ≥ 0. ∎
(The lines z_C ≥ 0 of clauses in no set (d_C = 0) are also used here. D1 is needed for all clauses.)

### Number of CP lines (O-notation)
One combination (t + m terms). **O(t + m)** counting additions of two terms. Coefficients at most d. Together with D3, O(tk + m).

### Correspondence with Lean and machine checks
- Lean: none (only recounting a sum of linear expressions)
- Machine check: for random F and arbitrary families (with repetitions, 200 instances) we checked that the linear expression of the sum agrees exactly with d·Σz − t
- VeriPB: part1 of vc.py is the case d = 1 (disjoint sets). Adding z ≥ 0 of the clauses in no set is the same

---

## D5 (first half of U5 step 5): Σz = (L − Q)/2 + 3Σ[t = 0], L ≤ I, Q = −σᵀM_Φσ

### Claim
(i) For each clause C, as linear expressions,
　**z_C = (L_C − Q_C)/2 + 3[t_C = 0]** (integer form: 2z_C = L_C − Q_C + 6[t_C = 0]).
Hence, with L := Σ_C L_C and Q := Σ_C Q_C, Σ_C z_C = (L − Q)/2 + 3Σ_C [t_C = 0].
(ii) With σ_u := 2x_u − 1, lin(σ_uσ_v) := 4y_uv − 2x_u − 2x_v + 1, A_uv := Σ_{C ∋ u, v} s_{C,u}s_{C,v} (u ≠ v, zero diagonal), and M_Φ the matrix of MT Definition 4.5 (for each clause C in which u and v occur, add +½ if the polarities differ and −½ if they agree; zero diagonal), we have M_Φ = −A/2, and as linear expressions
　**Q = Σ_{u<v} A_uv lin(σ_uσ_v) = ½·lin(σᵀAσ) = −lin(σᵀM_Φσ)**
(lin(σᵀBσ) := Σ_{u≠v} B_uv lin(σ_uσ_v) + Σ_v B_vv; the diagonal σ_v² is linearized to 1; the diagonals of A and M_Φ are 0).
(iii) With D_v := pos_v(F) − neg_v(F) and **I := Σ_v |D_v|** (the imbalance), L = Σ_v D_v σ_v, and **I − L ≥ 0 is a nonnegative integer combination of (B) (one line)**.

### Proof
**(i)** Compute as polynomials in ℓ. L_C = Σ_i (2ℓ_i − 1) = 2e₁ − 3. Q_C = Σ_{i<j}(2ℓ_i − 1)(2ℓ_j − 1) = 4e₂ − 2Σ_{i<j}(ℓ_i + ℓ_j) + 3 = 4e₂ − 4e₁ + 3 (each ℓ_i is in two pairs). Hence
　(L_C − Q_C)/2 = (2e₁ − 3 − 4e₂ + 4e₁ − 3)/2 = 3e₁ − 2e₂ − 3,
　3[t = 0] = 3(1 − e₁ + e₂ − e₃) = 3 − 3e₁ + 3e₂ − 3e₃,
and the sum is e₂ − 3e₃ = z (as polynomials). The substitution ℓ = x or 1 − x is a ring homomorphism, the result is multilinear since the three variables of the clause are distinct, and lin_C is linear, so this becomes an identity of linear expressions.
**Alternative proof from 8 points**: both sides are multilinear polynomials in x_a, x_b, x_d. At each 0/1 point, UB1.id_t (t = 1 + z + 2w − [t = 0]), UB1.id_Q (Q = 4([t = 0] + [t = 3]) − 1) and L = 2t − 3 give (L − Q)/2 = t − 1 − 2[t = 0] − 2w = z − 3[t = 0]. Hence the difference vanishes on {0,1}³, is the zero polynomial by Lemma U, and applying lin_C gives the identity. Summing over clauses gives the Σ_C form. ∎(i)

**(ii)** σ_{C,i} = s_{C,i}σ_{v_i} (if ℓ = x then 2x − 1 = σ_v; if ℓ = 1 − x then 1 − 2x = −σ_v). Hence as polynomials Q_C = Σ_{i<j} s_{C,i}s_{C,j} σ_{v_i}σ_{v_j}. The two variables of a clause are distinct, so the linearization of σ_uσ_v (u ≠ v), also under lin_C, is 4y_uv − 2x_u − 2x_v + 1 independently of the clause (y_uv is common to all clauses). Summing over clauses and collecting equal pairs {u, v} gives Q = Σ_{u<v} A_uv lin(σ_uσ_v). A is symmetric with zero diagonal, so Σ_{u≠v} A_uv lin(σ_uσ_v) = 2Q, i.e. Q = ½·lin(σᵀAσ). In MT Definition 4.5, for a pair (u, v) of clause C one adds +½ if the literals have different polarities (s_{C,u}s_{C,v} = −1) and −½ if they agree (= +1), so (M_Φ)_uv = Σ_C (−½ s_{C,u}s_{C,v}) = −A_uv/2. Hence lin(σᵀM_Φσ) = −½·lin(σᵀAσ) = −Q. Summarizing the signs: **Q = −σᵀM_Φσ, λ := λ_max(M_Φ) = λ_max(−A)/2 = λ_A/2, and making λ′Id − M_Φ positive definite ⇔ λ′_A Id + A (λ′_A = 2λ′)** [TN: the original says 正定値 (positive definite); with λ′ ≥ λ these matrices are positive semidefinite, which is what is used (M′ ⪰ 0 in D6 and in note.tex)]. ∎(ii)

**(iii)** L = Σ_C Σ_i s_{C,i} σ_{v_i} = Σ_v D_v σ_v = Σ_v D_v(2x_v − 1). Hence
　I − L = Σ_v (|D_v| − D_v(2x_v − 1)) = Σ_{D_v > 0} 2D_v·(1 − x_v) + Σ_{D_v < 0} 2|D_v|·x_v
(if D_v > 0, |D_v| − 2D_v x_v + D_v = 2D_v(1 − x_v); if D_v < 0, |D_v| − 2D_v x_v + D_v = −2D_v x_v = 2|D_v| x_v). The right-hand side is a sum of nonnegative integer multiples of the axioms 1 − x_v ≥ 0 and x_v ≥ 0 of (B), so **I − L ≥ 0 is one combination line**. ∎(iii)

### Number of CP lines (O-notation)
(i)(ii) are identities of linear expressions and use no lines (when the lines are added up in D6, we only use that the expressions agree). (iii) is one combination (at most n terms), O(n) counting additions of two terms. Coefficients at most 2·max_v |D_v| ≤ 2m.

### Correspondence with Lean and machine checks
- **Lean**: agreement at the 8 points follows from UB1.id_t, id_Q (and id_z, id_w) (the alternative proof above). The per-clause identity 2z = L − Q + 6[t = 0] is in Lean as UB2Ident.id_zLQ (lean/UB2T/UB2Flip.lean, `decide` over the 8 cases). **The lifting to a polynomial identity (Lemma U) and the linearization are outside Lean**. (ii)(iii) are also outside Lean.
- **Machine check**: we checked exactly (i) 2z − L + Q − 6[t = 0] = 0 (as polynomials) for clauses with all 8 sign patterns, the identity of the linear expressions of Σ_C for random F (200 instances), (iii) agreement of I − L with the combination of box axioms, and (ii) Q + lin(σᵀM_Φσ) = 0 with M_Φ built directly from the rule of MT Definition 4.5. Numerically we also checked Q = −σᵀM_Φσ and Σz − (L − Q)/2 = 3·#{t = 0}.
- **VeriPB**: VeriPB accepted the last line I − Q − 2t ≥ 0 (d = 1) of part1 of vc.py (which uses (i)(iii) directly).

### Note
The treatment of the diagonal in lin(σᵀBσ) of (ii) (σ_v² ↦ 1) has no effect in D5, since the diagonals of A and M_Φ are 0, but in Corollary C3 (D8) the matrix M′ = λ′_A Id + A has a diagonal that produces λ′_A·n. D8 uses the same convention (see the hypotheses of D6).

---

## D6 (U5 step 6): contradiction

### Hypotheses (the interfaces with the other parts)
- **(H2′)**: t ≥ d(I + λn)/2 + δ, δ > 0, λ := λ_max(M_Φ) (the exact value). t (the number of sets), I and d are integers, d ≥ 1.
- **Choice of λ′ and ε**: λ′ is a rational with λ ≤ λ′ ≤ λ + δ/(2dn), λ′_A := 2λ′, **ε := δ/d**. Such λ′ exists (e.g. with D := ⌈2dn/δ⌉ and λ′ := ⌈λD⌉/D, 0 ≤ λ′ − λ < 1/D ≤ δ/(2dn)). Since λ′_A = 2λ′ ≥ 2λ = λ_max(−A), M′ = λ′_A Id + A ⪰ 0, satisfying the hypothesis of Corollary C3. [TN: the note additionally requires λ′ ≤ λ + 1, i.e. λ′ − λ ≤ min(1, δ/(2dn)); this only restricts the choice further and does not affect D6.]
- **The line produced by Corollary C3** (D8; how it is received here): for an integer N ≥ 1 and an integer β, the CP line
　**N·lin(σᵀAσ) + β ≥ 0**, where β ≤ N(λ′_A n + ε)
(lin(σᵀAσ) follows the convention of D5 (ii); the diagonal of A is 0, so it equals 2Q. In part2 of vc.py, N = K²q and β = K²q·B_cert). This is "σᵀAσ ≥ −λ′_A n − ε", or written with Q, **−Q ≤ λ′n + ε/2** (ε is the bound Σ|E_ij| on the error in the normalization of A, the same ε = δ/d as in the formula for K in D8 of Appendix B).

### Claim
Under the hypotheses above, from the lines of D1, D3, D4, D5 and the line of Corollary C3, CP derives **0 ≥ 1** in 5 more lines (4 combinations + 1 division; O(m + n) terms in total). The final constant is at most −2Nδ, and the margin is δ/2 in units of t.

### Proof
Build the following 4 lines (to the right of each line, the hypotheses used for the agreement of the linear expressions).
- P₁ := d·Σ_{C∈F} z_C − t ≥ 0　(D4; from D3 and D1)
- P₂ := 2·P₁ + 6d·Σ_{C∈F}(−[t_C = 0] ≥ 0)　((3) of D1). The linear expression is 2dΣz − 6dΣ[t = 0] − 2t = **d(L − Q) − 2t** (D5 (i): 2Σz − 6Σ[t = 0] = L − Q)
- P₃ := P₂ + d·(I − L ≥ 0)　(D5 (iii)). The linear expression is **d(I − Q) − 2t**
- P₄ := 2N·P₃ + d·(N·lin(σᵀAσ) + β ≥ 0)　(Corollary C3). Since lin(σᵀAσ) = 2Q (D5 (ii)), the Q terms are −2NdQ + 2NdQ = 0, **all variables cancel**, and P₄ is the constant line **c ≥ 0, c := 2NdI + dβ − 4Nt** (an integer).

Bound c from above. From (H2′), 4Nt ≥ 2NdI + 2Ndλn + 4Nδ, and from Corollary C3, dβ ≤ dN(2λ′n + ε). Hence
　c ≤ 2NdI + dN(2λ′n + ε) − 2NdI − 2Ndλn − 4Nδ = N·(2d(λ′ − λ)n + dε − 4δ).
From λ′ − λ ≤ δ/(2dn), 2d(λ′ − λ)n ≤ δ, and from ε = δ/d, dε = δ. Hence
　**c ≤ N(δ + δ − 4δ) = −2Nδ < 0**.
c is an integer, so c ≤ −1. All variable coefficients of the line c ≥ 0 are 0 (divisible by |c|), so dividing by |c| gives ⌊c/|c|⌋ = −1, i.e. the line **−1 ≥ 0 (= 0 ≥ 1)**. ∎

**Margin of the condition**: c < 0 ⇔ t > d(I + β/(2N))/2, and β/(2N) ≤ λ′n + ε/2, so **δ > d((λ′ − λ)n + ε/2)/2** suffices. With the choices above the right-hand side is d(δ/(2d) + δ/(2d))/2 = δ/2 < δ. In general what is needed is 2d(λ′ − λ)n + dε < 4δ, and the choices above use only half of it (2δ).
**Remark on normalization**: writing Corollary C3 as "−Q ≤ λ′n + ε" reads ε as the error in the normalization of Q, and differs by a factor 2 in ε from the form above (−Q ≤ λ′n + ε/2). **It closes in either reading**: if the error in the normalization of Q is ε = δ/d, the condition needed is d(δ/(2d) + δ/d)/2 = 3δ/4 < δ. The formula for K in D8 uses ε = δ/d for Σ|E_ij| ≤ ε (the normalization of A), so in this appendix ε is the error in the normalization of A, and the form is −Q ≤ λ′n + ε/2.

### Number of CP lines (O-notation)
5 lines (P₁–P₄ and the division; counting the line P₁ of D4 and the final division, which could be omitted). P₁ has t + m terms, P₂ m + 1 terms, P₃ 2 terms, P₄ 2 terms (the derivation of the line of Corollary C3 used by P₄ is counted in the lines of D8). Counting additions of two terms, **O(t + m)**. The coefficients are about 6d in P₂ and 2N·6d = 12Nd in P₄, with O(log N + log d) bits. Since N = K²q (Corollary C3), this is O(log n) under K = poly(n, d, 1/δ) of D8, d ≤ poly(n) and δ ≥ n^{−c₀}.
**Number of lines of the whole U5 chain (D1–D6)**: the sum of O(m) for D1, O(tk) for D3, O(t + m) for D4, O(n) for D5 and O(t + m) for D6, **O(tk + m + n)** (tk ≤ dm). The lines of Corollary C3 (D8) are added to this. The n² in the main theorem's bound "the rest is O(tk + m + n²)" comes from the error terms of Corollary C3 (the per-pair McCormick lines, O(n²) of them), and does not contradict the above.

### Correspondence with Lean and machine checks
- **Lean**: none (a computation with rational inequalities). That a negative integer c is at most −1 is trivial.
- **Machine check**: in 10⁵ instances with d ∈ [1, 50], n ∈ [3, 400], and λ, δ (down to about 10^{−8}), λ′ ∈ [λ, λ + δ/(2dn)], β/N ∈ [2λ′n, 2λ′n + δ/d] drawn at random as rationals, taking t to be the smallest integer satisfying (H2′), we checked c ≤ −2δ (normalized to N = 1) (the minimum of −c/δ was 2.006, consistent with the theoretical lower limit 2).
- **VeriPB**: Gap = I + B_cert/2 − 2t in vc.py is exactly c/(2N) for d = 1 (P₄ divided by 2N). For random formulas of checkable size (n ≤ 60), (H2′) fails and Gap > 0 in all cases (no contradiction arises).

---

## Summary (D1, D3, D4, D5, D6)

| Part | Lines | Lean | Notes |
|---|---|---|---|
| D1 local facts | 14M + 9 ≤ 191 per clause (M = ‖g‖ + 1 ≤ 13), O(1) | Lemma S done in Lean (the part with x and pairs). The leaves are outside Lean (Var of LemmaCCert has no τ) | Note D1-1 (over F′ it does not follow by LP, 28/32; derived by D1 without going through SA product axioms), Note D1-2 (the reason the leaf LPs are solvable is steps 2 and 3) |
| D3 rounding per set | 4 lines per set (O(k)), O(tk) in total | U2_round, U2_int (only the integer part on values) | the constant is κ = N_E − \|E\| − 2W⁻_E |
| D4 overlap | 1 line (O(t + m)) | — | — |
| D5 Σz, L ≤ I, Q | identities use 0 lines, L ≤ I is 1 line (O(n)) | 8 points by id_t, id_Q (and id_z, id_w); the per-clause identity is id_zLQ. Lemma U and the linearization are outside Lean | align the diagonal convention with D8 |
| D6 contradiction | 5 lines (O(t + m)) | — | normalization of ε (A and Q differ by a factor 2, but it closes either way) |

**Conclusion**: steps 1 and 3–6 of the U5 chain close by the proofs above, assuming the axioms of F′, D2 (Lean), the line of Corollary C3 (D8), and (H2′).
