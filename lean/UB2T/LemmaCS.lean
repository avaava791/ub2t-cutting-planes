/-
著者：avaava791。2026-11-27 20:00 JST、Claude Code（Opus 5.5）、第28版 N2。
派生規則（有限和・定数 1・非負の係数の式）と、UB2_THEORY_v1 §3 の**補題 S**：
A + α x_i ≥ 0 と A + β (1 − x_i) ≥ 0 から、「2 行の非負の整数結合＋除算」を min(α, β) 回で A ≥ 0。
-/
import UB2T.LemmaC

namespace LemmaC

variable {n : ℕ}

theorem Derivable.congr {F G : Form n} (h : Derivable F) (hFG : F = G) : Derivable G := hFG ▸ h

/-- 有限和：G と各 f i が導出可能なら G + Σ_{i ∈ s} f i も -/
theorem derivable_add_sum {ι : Type*} (s : Finset ι) (f : ι → Form n) {G : Form n}
    (hG : Derivable G) (hf : ∀ i ∈ s, Derivable (f i)) : Derivable (G + ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hG
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h2 := hf a (Finset.mem_insert_self a s)
    refine (Derivable.add h1 h2).congr ?_
    rw [add_assoc, add_comm (f a)]

/-- 定数の行 1 ≥ 0（x_{i0} ≥ 0 と 1 − x_{i0} ≥ 0 の和）。変数が 1 つは要る -/
theorem derivable_one (i0 : Fin n) : Derivable ((0, 1) : Form n) := by
  have := Derivable.add (Derivable.ax (.lo i0)) (Derivable.ax (.hi i0))
  simpa [axF] using this

/-- 各変数の非負性の公理（x_i ≥ 0 か y_{ij} ≥ 0） -/
def nnAx : Var n → Ax n
  | .inl i => .lo i
  | .inr p => .m0 p

theorem axF_nnAx (v : Var n) : axF (nnAx v) = (e v, 0) := by cases v <;> rfl

/-- 係数も定数も非負の式は導出可能（変数が 1 つは要る） -/
theorem derivable_nonneg (i0 : Fin n) (F : Form n) (hc : ∀ v, 0 ≤ F.1 v) (hk : 0 ≤ F.2) :
    Derivable F := by
  have hG : Derivable ((F.2.toNat) • ((0, 1) : Form n)) := Derivable.smul _ (derivable_one i0)
  have h := derivable_add_sum Finset.univ (fun v => (F.1 v).toNat • axF (nnAx v)) hG
    (fun v _ => Derivable.smul _ (Derivable.ax _))
  refine h.congr (Prod.ext (funext fun w => ?_) ?_)
  · simp [axF_nnAx, Prod.fst_sum, Finset.sum_apply, e, Pi.single_apply,
      hc w]
  · simp [axF_nnAx, Prod.snd_sum, Int.toNat_of_nonneg hk]

/-! ### 補題 S -/

/-- x_i ≥ 0 の式と 1 − x_i ≥ 0 の式 -/
abbrev xF (i : Fin n) : Form n := axF (.lo i)
abbrev hF (i : Fin n) : Form n := axF (.hi i)

/-- 1 回の「結合＋除算」：c P + d Q（c, d ≥ 0 の整数）の全ての変数の係数が g > 0 で割り切れ、
R はそれを g で割ったもの（定数は切り捨て） -/
def Round (P Q R : Form n) : Prop :=
  ∃ c d : ℕ, ∃ g : ℤ, 0 < g ∧ (∀ v, g ∣ (c • P + d • Q).1 v) ∧ R = divF g (c • P + d • Q)

theorem Round.derivable {P Q R : Form n} (h : Round P Q R) (hP : Derivable P)
    (hQ : Derivable Q) : Derivable R := by
  obtain ⟨c, d, g, hg, hd, rfl⟩ := h
  exact Derivable.div g hg hd (Derivable.add (Derivable.smul c hP) (Derivable.smul d hQ))

/-- 固定の行 Q を使い、k 回の Round で P から R へ -/
inductive Rounds (Q : Form n) : ℕ → Form n → Form n → Prop
  | refl (P : Form n) : Rounds Q 0 P P
  | step {k : ℕ} {P R' R : Form n} : Round P Q R' → Rounds Q k R' R → Rounds Q (k + 1) P R

theorem Rounds.derivable {Q : Form n} {k : ℕ} {P R : Form n} (h : Rounds Q k P R)
    (hP : Derivable P) (hQ : Derivable Q) : Derivable R := by
  revert hP
  induction h with
  | refl => exact fun hP => hP
  | step hr _ ih => exact fun hP => ih (hr.derivable hP hQ)

/-- Round を作る道具：c P + d Q = g R + (0, r)、0 ≤ r < g -/
theorem round_of (P Q R : Form n) (c d : ℕ) (g : ℤ) (hg : 0 < g)
    (h1 : ∀ v, (c • P + d • Q).1 v = g * R.1 v) (r : ℤ) (h0 : 0 ≤ r) (hr : r < g)
    (h2 : (c • P + d • Q).2 = g * R.2 + r) : Round P Q R := by
  refine ⟨c, d, g, hg, fun v => ⟨R.1 v, h1 v⟩, Prod.ext (funext fun v => ?_) ?_⟩
  · simp only [divF]; rw [h1 v, Int.mul_ediv_cancel_left _ hg.ne']
  · simp only [divF, h2]
    rw [add_comm, Int.add_mul_ediv_left r R.2 hg.ne', Int.ediv_eq_zero_of_lt h0 hr, zero_add]

/-- x の側を 1 減らす：(a+β)(A + (a+1)x) + (A + β(1−x)) = (a+β+1)(A + a x) + β -/
theorem round_lo (A : Form n) (i : Fin n) (a β : ℕ) :
    Round (A + (a + 1) • xF i) (A + β • hF i) (A + a • xF i) := by
  refine round_of _ _ _ (a + β) 1 ((a + β + 1 : ℕ) : ℤ) (by positivity) (fun v => ?_) β
    (by positivity) (by push_cast; omega) ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, axF, Pi.neg_apply,
      xF, hF]
    simp only [nsmul_eq_mul]
    push_cast; ring
  · simp only [Prod.snd_add, Prod.smul_snd, nsmul_eq_mul, axF, xF, hF]
    push_cast; ring

/-- 1 − x の側を 1 減らす：(α+b)(A + (b+1)(1−x)) + (A + αx) = (α+b+1)(A + b(1−x)) + α -/
theorem round_hi (A : Form n) (i : Fin n) (α b : ℕ) :
    Round (A + (b + 1) • hF i) (A + α • xF i) (A + b • hF i) := by
  refine round_of _ _ _ (α + b) 1 ((α + b + 1 : ℕ) : ℤ) (by positivity) (fun v => ?_) α
    (by positivity) (by push_cast; omega) ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, axF, Pi.neg_apply,
      xF, hF]
    simp only [nsmul_eq_mul]
    push_cast; ring
  · simp only [Prod.snd_add, Prod.smul_snd, nsmul_eq_mul, axF, xF, hF]
    push_cast; ring

theorem rounds_lo (A : Form n) (i : Fin n) (β : ℕ) :
    ∀ α : ℕ, Rounds (A + β • hF i) α (A + α • xF i) A
  | 0 => by simpa using Rounds.refl (Q := A + β • hF i) A
  | α + 1 => by
    have := round_lo A i α β
    exact Rounds.step this (rounds_lo A i β α)

theorem rounds_hi (A : Form n) (i : Fin n) (α : ℕ) :
    ∀ β : ℕ, Rounds (A + α • xF i) β (A + β • hF i) A
  | 0 => by simpa using Rounds.refl (Q := A + α • xF i) A
  | β + 1 => by
    have := round_hi A i α β
    exact Rounds.step this (rounds_hi A i α β)

/-- **補題 S（回数つき）**：α ≤ β なら、固定の行 A + β(1 − x_i) を使う min(α, β) 回の Round で
A + α x_i から A へ。β ≤ α なら、A + α x_i を使う min(α, β) 回の Round で A + β(1 − x_i) から A へ -/
theorem lemmaS_rounds (A : Form n) (i : Fin n) (α β : ℕ) :
    (α ≤ β → Rounds (A + β • hF i) (min α β) (A + α • xF i) A) ∧
    (β ≤ α → Rounds (A + α • xF i) (min α β) (A + β • hF i) A) := by
  constructor
  · intro h; rw [min_eq_left h]; exact rounds_lo A i β α
  · intro h; rw [min_eq_right h]; exact rounds_hi A i α β

/-- **補題 S**：A + α x_i ≥ 0 と A + β(1 − x_i) ≥ 0 が導出可能なら A ≥ 0 も（α, β ≥ 0 の整数） -/
theorem lemmaS (A : Form n) (i : Fin n) (α β : ℕ) (h1 : Derivable (A + α • xF i))
    (h2 : Derivable (A + β • hF i)) : Derivable A := by
  rcases le_total α β with h | h
  · exact ((lemmaS_rounds A i α β).1 h).derivable h1 h2
  · exact ((lemmaS_rounds A i α β).2 h).derivable h2 h1

end LemmaC
