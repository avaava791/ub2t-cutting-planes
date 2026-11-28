/-
著者：avaava791。2026-11-27 20:48 JST、Claude Code（Opus 5.5）。
SatLean/SatLean/UB1.lean の監査の材料（CLAUDE.md「Lean での形式化の監査」）：
文の書き写し（型の一致）、定義の検算、仮定の非空性（実際の 2 節の偶数組で）、仮定を外したときの反例、#print axioms。
UB1.lean は書き換えていない。Mathlib 全体は import しない（UB1.lean の 2 つの import だけを経由する）。
-/
import UB2T.UB1

namespace UB1Audit
open UB1

/-! ### 0. 監査する 8 本の型の書き写し（逐語訳の対象がこの型であることの確認） -/
example : ∀ a b c : Bool, t a b c = 1 + z a b c + 2 * w a b c - t0 a b c := id_t
example : ∀ a b c : Bool, Q a b c = 4 * (t0 a b c + w a b c) - 1 := id_Q
example : ∀ a b c : Bool, z a b c = e2 a b c - 3 * e3 a b c := id_z
example : ∀ a b c : Bool, w a b c = e3 a b c := id_w
example : ∀ a b c : Bool, 1 ≤ t a b c → t a b c = 1 + z a b c + 2 * w a b c := id_t_sat
example : ∀ S E N R : ℤ, S = N + 2 * R → E ≤ S → Odd (E - N) → E + 1 ≤ S := U2_int
example : ∀ R E N : ℤ, E - N ≤ 2 * R → Odd (E - N) → E - N + 1 ≤ 2 * R := U2_round
example : ∀ St E N R W : ℤ, St = N + 2 * R → St = E + 2 * W → Odd (E - N) → False := U6_int

/-! ### 3. 定義の検算（手で値が分かる点） -/
example : v true = 1 ∧ v false = 0 := by decide
example : t true true false = 2 ∧ t false false false = 0 ∧ t true true true = 3 ∧ t false true false = 1 := by decide
example : z true true false = 1 ∧ z true true true = 0 ∧ z true false false = 0 ∧ z false false false = 0 := by decide
example : w true true true = 1 ∧ w true true false = 0 := by decide
example : t0 false false false = 1 ∧ t0 true false false = 0 := by decide
example : s true = 1 ∧ s false = -1 := by decide
-- Q(T,F,F) = (1)(−1) + (1)(−1) + (−1)(−1) = −1、Q(T,T,F) = 1 − 1 − 1 = −1、Q(T,T,T) = Q(F,F,F) = 3
example : Q true false false = -1 ∧ Q true true false = -1 ∧ Q true true true = 3 ∧ Q false false false = 3 := by decide
example : e2 true true false = 1 ∧ e3 true true false = 0 ∧ e2 true true true = 3 ∧ e3 true true true = 1 := by decide

/-- [t = 0] は 0/1 の値での Π(1 − ℓ)（UB1 U5 段 2 の右辺、修正 3-1 の Π） -/
theorem t0_eq_prod : ∀ a b c : Bool, t0 a b c = (1 - v a) * (1 - v b) * (1 - v c) := by decide

/-- UB1 U5 段 2 の形：t − 1 − z − 2w = −Π(1 − ℓ)（0/1 の値で） -/
theorem step2_form : ∀ a b c : Bool,
    t a b c - 1 - z a b c - 2 * w a b c = -((1 - v a) * (1 - v b) * (1 - v c)) := by decide

/-- 修正 3-1 の節ごとの形：t − 1 − 2w = z − Π(1 − ℓ) -/
theorem fix31_form : ∀ a b c : Bool,
    t a b c - 1 - 2 * w a b c = z a b c - (1 - v a) * (1 - v b) * (1 - v c) := by decide

/-- 修正 3-1 の ℓ の注：±1 の値で読むと Π(1 − ℓ) は 8 倍 -/
theorem pm_prod_eight : ∀ a b c : Bool, (1 - s a) * (1 - s b) * (1 - s c) = 8 * t0 a b c := by decide

/-- U5 段 5 の節ごとの形：節を満たす点で L_C − Q_C = 2z（L_C = Σ ±1 の値） -/
theorem step5_form : ∀ a b c : Bool, 1 ≤ t a b c → (s a + s b + s c) - Q a b c = 2 * z a b c := by decide

/-- U6 の節ごとの段：t が奇数なら t = 1 + 2w -/
theorem odd_t_form : ∀ a b c : Bool, t a b c % 2 = 1 → t a b c = 1 + 2 * w a b c := by decide

/-! ### 2. 仮定の非空性：実際の 2 節の偶奇の合わない偶数組
C₁ = x₁ ∨ x₂ ∨ x₃、C₂ = ¬x₁ ∨ x₂ ∨ x₃。各変数は 2 回現れ、|E| = 2、否定の出現 N = 1（|E| − N = 1 が奇数）。 -/

/-- S_E = t(C₁) + t(C₂)（リテラルの値で） -/
def S2 (x1 x2 x3 : Bool) : ℤ := t x1 x2 x3 + t (!x1) x2 x3

/-- U2_int の仮定 hS の中身をこの組で：S_E − N = 2R、R = x₂ + x₃（偶数の係数の 1 次式） -/
theorem S2_hS : ∀ x1 x2 x3 : Bool, S2 x1 x2 x3 = 1 + 2 * (v x2 + v x3) := by decide

/-- U2 の結論を全数で：両方の節を満たす全ての点で S_E ≥ |E| + 1 = 3 -/
theorem S2_U2 : ∀ x1 x2 x3 : Bool, 1 ≤ t x1 x2 x3 → 1 ≤ t (!x1) x2 x3 → 3 ≤ S2 x1 x2 x3 := by decide

/-- 同じ結論を U2_int から（実際の組の値が U2_int の 3 つの仮定を全て満たす） -/
theorem S2_U2_via (x1 x2 x3 : Bool) (h1 : 1 ≤ t x1 x2 x3) (h2 : 1 ≤ t (!x1) x2 x3) :
    2 + 1 ≤ S2 x1 x2 x3 :=
  U2_int (S2 x1 x2 x3) 2 1 (v x2 + v x3) (S2_hS x1 x2 x3) (by unfold S2; omega) ⟨0, by norm_num⟩

/-- 仮定を満たす点が実際にある（x = (T, T, F)：t(C₁) = 2、t(C₂) = 1、S = 3） -/
example : 2 + 1 ≤ S2 true true false := S2_U2_via true true false (by decide) (by decide)
example : S2 true true false = 3 := by decide

/-- U6 の結論を全数で：2 節を同時に「真の数が奇数」にする点は無い（3XOR として矛盾） -/
theorem S2_U6 : ∀ x1 x2 x3 : Bool, ¬ (t x1 x2 x3 % 2 = 1 ∧ t (!x1) x2 x3 % 2 = 1) := by decide

/-- 同じ結論を U6_int から（実際の組の値が U6_int の仮定 h1・h2・hodd を満たす） -/
theorem S2_U6_via (x1 x2 x3 : Bool) (h1 : t x1 x2 x3 = 1 + 2 * w x1 x2 x3)
    (h2 : t (!x1) x2 x3 = 1 + 2 * w (!x1) x2 x3) : False :=
  U6_int (S2 x1 x2 x3) 2 1 (v x2 + v x3) (w x1 x2 x3 + w (!x1) x2 x3)
    (S2_hS x1 x2 x3) (by unfold S2; omega) ⟨0, by norm_num⟩

/-- その他の非空性：id_t_sat・U2_round の仮定を満たす値 -/
example : t true false false = 1 + z true false false + 2 * w true false false :=
  id_t_sat true false false (by decide)
example : (2 : ℤ) - 1 + 1 ≤ 2 * 1 := U2_round 1 2 1 (by norm_num) ⟨0, by norm_num⟩

/-- U6_int は結論が False なので、仮定のどの 2 つも同時に満たせることを示す（3 つ揃って初めて矛盾） -/
example : ∃ St E N R W : ℤ, St = N + 2 * R ∧ St = E + 2 * W := ⟨2, 2, 0, 1, 0, by norm_num, by norm_num⟩
example : ∃ St E N R : ℤ, St = N + 2 * R ∧ Odd (E - N) := ⟨1, 2, 1, 0, by norm_num, ⟨0, by norm_num⟩⟩
example : ∃ St E N W : ℤ, St = E + 2 * W ∧ Odd (E - N) := ⟨2, 2, 1, 0, by norm_num, ⟨0, by norm_num⟩⟩

/-! ### 4. 仮定を外すと偽 -/

/-- U2_int から hodd を外すと偽（S = E = 2、N = 0、R = 1） -/
theorem U2_no_hodd : ¬ (∀ S E N R : ℤ, S = N + 2 * R → E ≤ S → E + 1 ≤ S) := fun h => by
  have := h 2 2 0 1 (by norm_num) (by norm_num); omega

/-- U2_int から hge を外すと偽（S = 1、E = 2、N = 1、R = 0） -/
theorem U2_no_hge : ¬ (∀ S E N R : ℤ, S = N + 2 * R → Odd (E - N) → E + 1 ≤ S) := fun h => by
  have := h 1 2 1 0 (by norm_num) ⟨0, by norm_num⟩; omega

/-- U2_int から hS を外すと偽（S = E = 2、N = 1） -/
theorem U2_no_hS : ¬ (∀ S E N : ℤ, E ≤ S → Odd (E - N) → E + 1 ≤ S) := fun h => by
  have := h 2 2 1 (by norm_num) ⟨0, by norm_num⟩; omega

/-- hS が運ぶのは偶奇だけ：S − N が偶数でありさえすれば同じ結論（R の中身は使われない） -/
theorem U2_int_parity (S E N : ℤ) (hS : Even (S - N)) (hge : E ≤ S) (hodd : Odd (E - N)) :
    E + 1 ≤ S := by
  obtain ⟨r, hr⟩ := hS
  obtain ⟨k, hk⟩ := hodd
  omega

/-- U2_round から hodd を外すと偽（R = 1、E = 2、N = 0） -/
theorem U2_round_no_hodd : ¬ (∀ R E N : ℤ, E - N ≤ 2 * R → E - N + 1 ≤ 2 * R) := fun h => by
  have := h 1 2 0 (by norm_num); omega

/-- U2_round から h を外すと偽（R = 0、E = 1、N = 0） -/
theorem U2_round_no_h : ¬ (∀ R E N : ℤ, Odd (E - N) → E - N + 1 ≤ 2 * R) := fun h => by
  have := h 0 1 0 ⟨0, by norm_num⟩; omega

/-- U6_int から hodd を外すと偽（St = 2、E = 2、N = 0、R = 1、W = 0） -/
theorem U6_no_hodd : ¬ (∀ St E N R W : ℤ, St = N + 2 * R → St = E + 2 * W → False) := fun h =>
  h 2 2 0 1 0 (by norm_num) (by norm_num)

/-- U6_int から h2 を外すと偽（St = 1、E = 2、N = 1、R = 0） -/
theorem U6_no_h2 : ¬ (∀ St E N R : ℤ, St = N + 2 * R → Odd (E - N) → False) := fun h =>
  h 1 2 1 0 (by norm_num) ⟨0, by norm_num⟩

/-- U6_int から h1 を外すと偽（St = 2、E = 2、N = 1、W = 0） -/
theorem U6_no_h1 : ¬ (∀ St E N W : ℤ, St = E + 2 * W → Odd (E - N) → False) := fun h =>
  h 2 2 1 0 (by norm_num) ⟨0, by norm_num⟩

/-- id_t_sat から 1 ≤ t を外すと偽（全て偽の点。同時に id_t の − [t=0] の項が要ることも示す） -/
theorem id_t_sat_no_hyp : ¬ (∀ a b c : Bool, t a b c = 1 + z a b c + 2 * w a b c) := fun h =>
  absurd (h false false false) (by decide)

/-- 実際の組で、偶奇の合う組（N = 0：C₁ = x₁∨x₂∨x₃、C₂ = x₁∨x₂∨x₃ の 2 回）では S_E = |E| が起こりうる -/
example : t true false false + t true false false = 2 := by decide

end UB1Audit

/-! ### 5. 公理 -/
#print axioms UB1.id_t
#print axioms UB1.id_Q
#print axioms UB1.id_z
#print axioms UB1.id_w
#print axioms UB1.id_t_sat
#print axioms UB1.U2_int
#print axioms UB1.U2_round
#print axioms UB1.U6_int
#print axioms UB1Audit.t0_eq_prod
#print axioms UB1Audit.step2_form
#print axioms UB1Audit.fix31_form
#print axioms UB1Audit.pm_prod_eight
#print axioms UB1Audit.step5_form
#print axioms UB1Audit.odd_t_form
#print axioms UB1Audit.S2_hS
#print axioms UB1Audit.S2_U2
#print axioms UB1Audit.S2_U2_via
#print axioms UB1Audit.S2_U6
#print axioms UB1Audit.S2_U6_via
#print axioms UB1Audit.U2_no_hodd
#print axioms UB1Audit.U2_no_hge
#print axioms UB1Audit.U2_no_hS
#print axioms UB1Audit.U2_int_parity
#print axioms UB1Audit.U2_round_no_hodd
#print axioms UB1Audit.U2_round_no_h
#print axioms UB1Audit.U6_no_hodd
#print axioms UB1Audit.U6_no_h2
#print axioms UB1Audit.U6_no_h1
#print axioms UB1Audit.id_t_sat_no_hyp
