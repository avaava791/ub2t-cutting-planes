Author: avaava791.

*English translation (2026-11-29) of `docs/lemma_D10prime_ja.md` (sha256 27c78521…). The mathematics is unchanged; symbols follow `note.tex`. Lemma D10′ is Lemma 2 of the note (`lem:scaling`); "Theorem 2 of statement_final" is Theorem 5 of the note (`thm:rand`). FKO = [FKO06], MT = [MT11], Bandeira–van Handel = [BvH16] in the bibliography of the note. Translator's notes are marked [TN].*

# Lemma D10′ (the probabilistic part of (H2′))

## Models
- **Model R (with repetitions)**: the m clauses are drawn independently and uniformly from the 8·C(n,3) 3-clauses (three distinct variables, 8 sign patterns). The clause indices 1..m are distinguished (the same clause may occur twice).
- **Model D (without repetitions)**: a uniform subset of m distinct 3-clauses. This is the same distribution as Model R conditioned on "all clauses are distinct".
- A 3-clause = (a set of three variables = a hyperedge) + (signs). **In Model R** the sequence of hyperedges and the signs are independent, and the signs of each clause are uniform (8 patterns). The parity of the number of negations of each clause, b_C ∈ {0,1}, is uniform, independent across clauses and independent of the hyperedges. (In Model D this is false: if the same hyperedge occurs twice, the signs of the two clauses are forced to differ. All proofs are done in Model R, and at the end we pass to Model D by conditioning.)
- Notation: β := m/n. m = c·n^{1.4} (β = c·n^{0.4}).

## Claim
There are constants c₁ ≥ 1 and a₁, κ, f > 0 with the following property. When c ≥ c₁ is an integer multiple c = L·c₁ of c₁ (for general c see (iv) below), a random 3-CNF F with m = c·n^{1.4} clauses in Model R or Model D, with probability 1 − o(1),
- (i) has a family of inconsistent even sets of size t ≥ L·a₁·n^{1.4} in which **every clause occurs at most d := ⌈f·n^{0.2}⌉ times** (probability 1 − L·e^{−Ω(n)} − o(1));
- (ii) satisfies I ≤ 2n√β (probability 1 − e^{−θ²n/18}, θ := 2 − √3);
- (iii) satisfies ‖M_Φ‖_op ≤ κ·√β, in particular λ := λ_max(M_Φ) ≤ κ·√β (probability 1 − o(1); derived by us from Bandeira–van Handel Corollary 3.12; κ = 12 is an absolute constant);
- together, **t − d(I + λn)/2 ≥ n^{1.4}·( a₁·c/c₁ − f(2 + κ)√c/2 ) − O(n^{1.2}√c)**. The right-hand side is Θ(c·n^{1.4}) when c ≥ c* := max(c₁, 16(f(2 + κ)c₁/a₁)²) (this c* suffices also when c is not an integer multiple of c₁ (see (iv))); in particular δ := t − d(I + λn)/2 ≥ n^{−c₀} holds ((H2′)). The ratio t/[d(I + λn)/2] is Ω(√c).

Dependencies: FKO Lemma B.6 (proved in Appendix B of FKO, probability 0.9 + o(1); model H(n, p), p = n^{−1.6}) and Bandeira–van Handel Corollary 3.12 (step 6). It does not depend on FKO Lemma 3.3. **It does not depend on the Talagrand part of FKO Corollary 3.5 or on the observations of §3.1 (the connectivity argument, the change of models)** (in FKO the proofs of both are omitted).

## The form used from FKO
**(B.6)** (see the relevant passages of FKO below) There are constants a₀ > 0, f₀ > 0 and k = Θ(n^{0.2}) such that H(n, p) (each 3-element set is a hyperedge independently with probability p = n^{−1.6}) has, with probability 0.9 + o(1), a family of T₀ ≥ a₀·n^{1.4} **distinct** even subhypergraphs (every vertex has even degree), each hyperedge being contained in at most f₀·n^{0.2} of them (Lemma B.6(iii): (12 + o(1))n^{−1.4}μk = O(k)).
- **Relevant passages of FKO**: p. 17 (Appendix B.2): H₁, H₂, … is an enumeration of "all 2-regular hypergraphs on k vertices with the expansion property" and they are **distinct**. k = 2e·n^{0.2} + 4.5 log n − c₁′ (an integer) is chosen so that the expectation μ lies in c′·n^{1.4}/2 ≤ μ ≤ c′·n^{1.4} (c′ is a small constant of FKO; c₁′ and c′ here are different from the c and c₁ of the density in this document). p. 20 (Lemma B.6): with probability 0.9 + o(1) there is a nearly disjoint family (any two share at most one hyperedge) with (i) more than (1 + o(1))μ/2 members, (ii) the expansion property, (iii) each hyperedge contained in at most (12 + o(1))n^{−1.4}μk of them. **Hence the size is ≥ (c′/4 − o(1))n^{1.4} (a₀ = c′/4 suffices) and the overlap is ≤ (12 + o(1))c′k = O(n^{0.2})**. We read "2c n^{1.4} ≤ μ ≤ c n^{1.4}" in the proof on p. 21 as a misprint for the c/2 of p. 17 (the definition on p. 17 is the correct one). The model is H(n, p), p = n^{−1.6}. The strengthening to 1 − e^{−n^{0.8+o(1)}} is stated in the Remark on p. 21 with "details omitted" (this document does not use it).
  - Since the family consists of distinct sets, it satisfies the hypothesis of (S) in step 1 ("nearly disjoint" is not needed, but it holds).

## Proof
### Step 1: signs (the number of inconsistent sets) — without Talagrand
Fix the hyperedges, and take distinct even subhypergraphs E_1, …, E_T (distinct and nonempty as sets of clause indices) **chosen from the hyperedges alone, without looking at the signs**. E_j is an inconsistent set if and only if X_j := ⊕_{C ∈ E_j} b_C = 1 (in an even set every variable occurs an even number of times, so the set is inconsistent ⇔ the total number of negations is odd).
**(S)** b is a vector of uniform independent bits on {0,1}^m, so X_j = ⟨1_{E_j}, b⟩ (a linear form over GF(2)). When E_j ≠ E_l and both are nonempty, the vectors 1_{E_j}, 1_{E_l} are linearly independent over GF(2), so (X_j, X_l) is uniform on {0,1}². Hence the X_j are **pairwise independent** and each X_j is uniform.
For X := Σ_j X_j, E X = T/2 and Var X = T/4. By Chebyshev, P(X < T/2 − T^{2/3}) ≤ (T/4)/T^{4/3} = T^{−1/3}/4.
The family that keeps only the inconsistent sets has, for every clause, an overlap at most that of the original family (being a subfamily).

### Step 2: the median at the base density (Model R, m₁ := c₁·n^{1.4})
**Transfer of models (H(n, p) → Model R).** The property Q_x := "there is a family of distinct even subhypergraphs of size ≥ x in which every clause occurs at most d times" is preserved by adding hyperedges (monotone increasing).
- The number of hyperedges of H(n, p) is M ~ Bin(C(n,3), p), E M = C(n,3)p = (1 + o(1))n^{1.4}/6. Choose c₁ so that n^{1.4}·c₁ ≥ 2·E M (c₁ ≥ 1/3 suffices; it may be enlarged below); then P(M > m₁) = o(1) (Chebyshev).
- H(n, p) conditioned on M is a uniform subset with M elements. The probability of a monotone property is nondecreasing in the size of the subset, so P_{subset m₁}(Q_x) ≥ P_{H(n,p)}(Q_x) − P(M > m₁).
- The sequence of hyperedges of Model R (m₁ of them, with repetitions) is a sequence of distinct hyperedges with probability 1 − O(m₁²/n³) = 1 − O(c₁²n^{−0.2}), and conditioned on being distinct it is a uniform subset with m₁ elements. Hence P_R(Q_x) ≥ P_{subset}(Q_x) − o(1).
(For a sequence with repetitions, a family is read as sets of clause indices. Even when a hyperedge is repeated, the indices are distinguished.)
From the above and (B.6), with x₀ := a₀·n^{1.4} and d := ⌈f₀·n^{0.2}⌉, P_R(the hyperedges satisfy Q_{x₀}) is at least 0.9 + o(1). The signs are independent of the hyperedges, so applying step 1,
**t_d(F) ≥ x₀/2 − x₀^{2/3}** holds with probability at least 0.9 + o(1). Here t_d(F) := "the largest size of a family of inconsistent even sets in which every clause occurs at most d times".

### Step 3: concentration (McDiarmid)
The m clauses of Model R are independent coordinates. t_d **changes by at most d when one clause is replaced**: discarding from the family the sets that contain the replaced clause (at most d of them) leaves a family for the new formula (the overlaps do not increase). The same holds in the other direction. By McDiarmid's bounded-differences inequality, for every s > 0,
　P(|t_d − E t_d| ≥ s) ≤ 2·exp(−2s²/(m d²)).
With m = m₁ = c₁n^{1.4}, d = Θ(n^{0.2}) and s = x₀/8 = Θ(n^{1.4}), the right-hand side is exp(−Ω(n)) (the exponent is 2s²/(m₁d²) = Θ(n^{2.8}/(n^{1.4}·n^{0.4})) = Θ(n)).
Since the probability 0.9 + o(1) of step 2 (at least 1/2 for large n) exceeds 2e^{−Ω(n)}, we get E t_d ≥ x₀/2 − x₀^{2/3} − s (otherwise P(t_d ≥ x₀/2 − x₀^{2/3}) ≤ P(t_d ≥ E t_d + s) would be too small). Hence
　**P_R( t_d(F) < x₀/2 − x₀^{2/3} − 2s ) ≤ 2e^{−Ω(n)}**, and x₀/2 − x₀^{2/3} − 2s ≥ x₀/8 = (a₀/8)n^{1.4} (for large n).
Put a₁ := a₀/8 and f := f₀.

### Step 4: splitting into blocks (c = L·c₁, Model R)
Split the m = L·m₁ clauses by index into L blocks (m₁ each). In Model R the blocks are **independent and identically distributed** (exchangeable; each block is Model R with m₁ clauses). Applying step 3 to each block and the union bound, with probability ≥ 1 − 2L·e^{−Ω(n)} every block has a family (size ≥ a₁·n^{1.4}, overlap ≤ d).
The union of the L families is a family for the whole F, and since the sets of different blocks consist of different clause indices, **the overlap of every clause stays at d and does not increase**. The size is t ≥ L·a₁·n^{1.4} = (c/c₁)·a₁·n^{1.4}. Being an inconsistent even set is a property of each set, so it is preserved.
((i) says that t is proportional to c while d is kept fixed independently of c.)

### Step 5: the imbalance I (Model R, our own proof)
D_v := pos_v − neg_v is the sum of the contributions of the m clauses (±1 if the clause contains v, 0 otherwise); the contributions are independent with mean 0 (the signs are uniform), and the expectation of the square is P(v ∈ C) = 3/n. Hence E D_v² = 3m/n = 3β, **E|D_v| ≤ √(3β)**, and E I ≤ √3·n√β.
I changes by at most 6 when one clause is replaced (the three literals of the removed clause change the |D_v| by at most 3 in total, and those of the added clause by at most 3). By McDiarmid, P(I ≥ E I + s) ≤ exp(−2s²/(36m)). With s := θn√β the exponent is 2θ²n²β/(36·nβ) = **θ²n/18**. With θ := 2 − √3 (θ ≈ 0.268), **I ≤ 2n√β** with probability ≥ 1 − e^{−θ²n/18}.
(In Model D the failure probability is at most the value for Model R divided by P(distinct) = 1 − o(1): P_D(bad) ≤ P_R(bad)/P_R(distinct).)

### Step 6: λ (from Bandeira–van Handel, without FKO Lemma 3.3; we also obtain the operator norm)
FKO Lemma 3.3 is not used (because the Füredi–Komlós result cited in the outline in Appendix A of FKO appears, in its original form, not to be sufficient in this sparse regime).
**Citation**: Bandeira–van Handel, *Sharp nonasymptotic bounds on the norm of random matrices with independent entries*, Ann. Probab. 44(4) (2016) 2479–2506 (arXiv:1408.6185), **Corollary 3.12**: for an n×n symmetric matrix X whose entries {X_ij : i ≤ j} are independent, **symmetrically distributed** and bounded, for every 0 < ε ≤ 1/2 and t ≥ 0,
　P[ ‖X‖ ≥ (1 + ε)·2σ̃ + t ] ≤ n·exp(−t²/(c̃_ε σ̃_*²)), σ̃ := max_i √(Σ_j E X_ij²), σ̃_* := max_{ij} ‖X_ij‖_∞ (c̃_ε is a constant depending only on ε).

**Model B (independent inclusion)**: each of the 8C(n,3) 3-clauses is included independently with probability p := m/(8C(n,3)) (the model of FKO Appendix A). The number of clauses is M ~ Bin(8C(n,3), p), E M = m.
**Decomposition**: order the variables of a clause as i₁ < i₂ < i₃; one clause adds ±1/2 to the three entries (i₁,i₂), (i₁,i₃), (i₂,i₃) of M_Φ (and to the symmetric positions). For each pair of positions π ∈ {(1,2), (1,3), (2,3)}, let M^{(π)} be the matrix collecting only the contributions at that pair of positions; then M_Φ = M^{(12)} + M^{(13)} + M^{(23)}.
- The (i, j) entry (i < j) of M^{(π)} is X_ij = ½Σ_{C ∈ 𝒞_π(i,j)} s_C·1[C is included]. 𝒞_π(i,j) is the set of 3-clauses whose pair of positions π falls on (i, j) (at most n choices of the third variable × 8 signs, so at most 8n clauses), and s_C ∈ {±1} is +1 if the polarities of the two literals differ and −1 if they are equal.
- **Independence**: the sets 𝒞_π(i,j) for different (i, j) are pairwise disjoint (once the pair of positions π is fixed, a clause determines (i, j) uniquely), so {X_ij : i < j} are independent. The diagonal is 0.
- **Symmetric distribution**: on 𝒞_π(i,j) the map "flip the sign of the literal of variable i" is a bijection; it preserves the inclusion probability and flips all s_C. Hence X_ij and −X_ij have the same distribution, with mean 0.
- **Variance**: E X_ij² = ¼Σ_C p(1 − p) ≤ ¼·8n·p = 2np. The row sums are Σ_j E X_ij² ≤ n·2np = 2n²p = 2n²m/(8C(n,3)) ≤ 1.6β (for large n, 2n²·6m/(8n³(1 − O(1/n))) = 1.5β(1 + O(1/n))). Hence σ̃ ≤ √(1.6β).
- **Making the entries bounded (truncation)**: N_ij := |𝒞_π(i,j) ∩ F| (the number of included clauses). P(N_ij ≥ 7) ≤ C(8n, 7)p⁷ ≤ (8np)⁷ = O((β/n)⁷). Since β/n = c·n^{−0.6}, the union bound over n² entries gives O(c⁷n^{2−4.2}) = O(c⁷n^{−2.2}). Let X̃_ij := X_ij·1[N_ij ≤ 6]; then X̃ is independent and symmetric (the truncation event is preserved by the sign flip above), |X̃_ij| ≤ 3 and E X̃_ij² ≤ E X_ij². With probability 1 − O(c⁷n^{−2.2}), X̃ = M^{(π)}.
- Apply Corollary 3.12 to X̃ with ε = 1/2 and t := C₀√(log n): P[‖X̃‖ ≥ 3σ̃ + C₀√log n] ≤ n·exp(−C₀² log n/(9c̃)) ≤ n^{−3} (C₀ is determined by c̃ alone).
- Hence in Model B, with probability 1 − O(c⁷n^{−2.2}) − O(n^{−3}), for all three π we have ‖M^{(π)}‖ ≤ 3√(1.6β) + C₀√log n, and therefore
　**‖M_Φ‖_op ≤ 3·(3√(1.6β) + C₀√log n) ≤ κ√β**, κ := 12 (since 9√1.6 ≈ 11.38, it suffices that 3C₀√log n ≤ 0.6√β; as β ≥ n^{0.4} this holds when n is at least a value determined by C₀ alone. κ is **an absolute constant independent of β and c**).
- In particular λ = λ_max(M_Φ) ≤ κ√β and |λ_min(M_Φ)| ≤ κ√β.

**Transfer to Models D and R**: Model B conditioned on "M = m" is a uniform set of m distinct clauses (Model D). P(M = m) ≥ 1/(3√m) (near the mode of the binomial distribution, for large n) = Ω(c^{−1/2}n^{−0.7}). Hence
　P_D(‖M_Φ‖ > κ√β) ≤ P_B(‖M_Φ‖ > κ√β)/P_B(M = m) = O(c⁷n^{−2.2} + n^{−3})·O(√c·n^{0.7}) = O(c^{7.5}n^{−1.5}) = o(1).
For Model R: Model R conditioned on "the clauses are distinct" is Model D, so P_R(bad) ≤ P_D(bad) + P_R(the clauses are not distinct) = o(1).
(λ is not a monotone property, but the argument of dividing by the conditioning probability does not use monotonicity.)
- Note: λ changes by at most 1 when one clause is added or removed, and by at most 2 when one is replaced, but with McDiarmid the deviation is of order √m, larger than O(√β), so it cannot be used for concentration (we use the concentration of Corollary 3.12 above).

**Dependencies**: step 6 does not depend on FKO Lemma 3.3. **The only dependence on FKO is Lemma B.6** (proved in Appendix B of FKO; FKO p. 17, pp. 20–21).
**By-product**: the operator norm ‖M_Φ‖_op ≤ κ√β. μ_max = λ′_A + λ_max(A) = λ′_A − 2λ_min(M_Φ) ≤ λ′_A + 2κ√β = O(√β). In this case the number of lines of the squares becomes (in the form of a power of n) O(n⁷) (Theorem 2 of `statement_final_ja.md` [TN: English translation `docs/en/statement_final.md`; Theorem 5 of the note]) (no lower bound on λ is needed; to write it in the γ-form as O(n⁷/γ³) one would also need λ = Ω(√β)).

### Step 7: combining
All events of steps 4–6 occur with probability 1 − 2L·e^{−Ω(n)} − e^{−θ²n/18} − o(1) = 1 − o(1) (L is a constant). Then d = ⌈f·n^{0.2}⌉ ≤ f·n^{0.2} + 1, and
　d(I + λn)/2 ≤ (f·n^{0.2} + 1)(2 + κ)·n√β/2 = f(2 + κ)√c·n^{1.4}/2 + O(√c·n^{1.2})
(n√β = √c·n^{1.2}). Together with t ≥ (c/c₁)·a₁·n^{1.4} this gives the inequality of the claim. If c ≥ c* (= max(c₁, 16(f(2 + κ)c₁/a₁)²)), the right-hand side is ≥ (a₁·c/(2c₁))n^{1.4} − O(√c n^{1.2}) = Θ(c·n^{1.4}), and the ratio is t/[d(I + λn)/2] ≥ 2a₁√c/(c₁f(2 + κ)) − o(1) = Ω(√c).
**To Model D**: divide the probability of the bad events above by P_R(distinct) = 1 − O(c²n^{−0.2}) (as in the parenthesis of step 5). The hypothesis "the clauses are distinct" of the deterministic part holds automatically in Model D, and in Model R with this probability. ∎

### (iv) When c is not an integer multiple of c₁
For c ≥ c₁ let L := ⌊c/c₁⌋ ≥ c/(2c₁), and apply step 4 to the first L·m₁ clauses (the remaining clauses are not used in the family; the overlap and the lower bound on t do not change). For I and λ apply steps 5 and 6 to the whole F. Since t ≥ (c/(2c₁))a₁·n^{1.4}, the computation of step 7 becomes the one with c/c₁ replaced by c/(2c₁), and for c ≥ c* = max(c₁, 16(f(2 + κ)c₁/a₁)²) the right-hand side is ≥ (a₁·c/(4c₁))n^{1.4} − O(√c n^{1.2}) (the 16 in c* includes this readjustment). The lower bound on the ratio becomes worse only by a constant factor and remains Ω(√c).

## Origin of the constants (summary)
| Constant | Meaning | Origin |
|---|---|---|
| c₁ | base density (m₁ = c₁n^{1.4}) | the margin for transferring p = n^{−1.6} of FKO Lemma B.6 (E M ≈ n^{1.4}/6) to Model R (step 2). c₁ ≥ 1 comes from β ≥ n^{2/5} in step 6 |
| a₁ | number of sets per base block / n^{1.4} | a₀/8: size a₀n^{1.4} of the family of B.6, halved by the signs (step 1), and the margin s = x₀/8 used twice in the concentration (step 3) |
| f | overlap of each clause / n^{0.2} | the O(k) of B.6(iii), k = Θ(n^{0.2}) |
| (2) | I ≤ 2n√β | E\|D_v\| ≤ √(3β) and McDiarmid (θ = 2 − √3) (step 5) |
| κ | ‖M_Φ‖_op ≤ κ√β | step 6: Bandeira–van Handel Corollary 3.12, σ̃ ≤ √(1.6β), truncation \|X̃\| ≤ 3. κ = 12 is an absolute constant |
| c* | lower limit on c for the margin to be Θ(c n^{1.4}) | max(c₁, 16(f(2 + κ)c₁/a₁)²) (step 7 and (iv); max to guarantee c* ≥ c₁) |
