/-
著者：avaava791。2026-11-27 20:06 JST、Claude Code（Opus 5.5）、第28版 N2。
UB2_THEORY_v1 §3 の**補題 C（クリーク不等式）を一般の重みで**。
重み u : Fin n → ℕ、K := Σ u_i x_i、P := Σ_{i<j} u_i u_j y_{ij} + Σ_i C(u_i, 2) x_i、
T_a：P − aK + C(a+1, 2) ≥ 0。全ての整数 a で、T_a は McCormick と箱の公理から CP で導出可能（n ≥ 1）。
証明は変数を 1 つずつ足す帰納法（§3 の証明）。各段で補題 S を使う。行数の評価（O(s³)）は形式化していない。
-/
import UB2T.LemmaCS
import Mathlib.Algebra.Ring.Int.Parity

namespace LemmaC

variable {n : ℕ}

/-! ### 二項係数 C(m, 2) を整数で -/

/-- C(m, 2) = m(m − 1)/2（m(m − 1) は偶数なので割り切れる） -/
def c2 (m : ℤ) : ℤ := m * (m - 1) / 2

theorem two_mul_c2 (m : ℤ) : 2 * c2 m = m * (m - 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self m))

theorem c2_nonneg (m : ℤ) : 0 ≤ c2 m := by
  have h := two_mul_c2 m
  have : 0 ≤ m * (m - 1) := by
    rcases le_or_gt m 0 with h' | h'
    · nlinarith
    · nlinarith
  linarith

/-! ### K、P、T_a -/

/-- K = Σ_i w_i x_i -/
def Kf (w : Fin n → ℕ) : Form n := (Sum.elim (fun k => (w k : ℤ)) (fun _ => 0), 0)

/-- P = Σ_{i<j} w_i w_j y_{ij} + Σ_i C(w_i, 2) x_i -/
def Pf (w : Fin n → ℕ) : Form n :=
  (Sum.elim (fun k => c2 (w k)) (fun p => (w p.1.1 : ℤ) * w p.1.2), 0)

/-- T_a = P − aK + C(a+1, 2)：x_k の係数 C(w_k, 2) − a w_k、y_{ij} の係数 w_i w_j、定数 C(a+1, 2) -/
def Tf (w : Fin n → ℕ) (a : ℤ) : Form n :=
  (Sum.elim (fun k => c2 (w k) - a * w k) (fun p => (w p.1.1 : ℤ) * w p.1.2), c2 (a + 1))

theorem Tf_eq (w : Fin n → ℕ) (a : ℤ) :
    Tf w a = Pf w - a • Kf w + ((0 : Var n → ℤ), c2 (a + 1)) := by
  refine Prod.ext (funext fun v => ?_) ?_
  · cases v <;> simp [Tf, Pf, Kf]
  · simp [Tf, Pf, Kf]

/-- a ≤ 0 なら T_a の係数と定数は全て非負なので導出可能 -/
theorem derivable_Tf_of_nonpos (i0 : Fin n) (w : Fin n → ℕ) {a : ℤ} (ha : a ≤ 0) :
    Derivable (Tf w a) := by
  refine derivable_nonneg i0 _ (fun v => ?_) (c2_nonneg _)
  cases v with
  | inl k =>
    simp only [Tf, Sum.elim_inl]
    have h1 := c2_nonneg (w k)
    have h2 : 0 ≤ -a * (w k : ℤ) := mul_nonneg (by linarith) (by positivity)
    linarith
  | inr p => simp only [Tf, Sum.elim_inr]; positivity

/-! ### 順序を問わない対の変数と、McCormick の 3 本目の和 -/

/-- y_{ij}（i ≠ j、順序を問わない。i = j のときは使わない） -/
def pv (i j : Fin n) : Var n :=
  if h : i < j then .inr ⟨(i, j), h⟩ else if h' : j < i then .inr ⟨(j, i), h'⟩ else .inl i

theorem pv_of_lt {i j : Fin n} (h : i < j) : pv i j = .inr ⟨(i, j), h⟩ := by simp [pv, h]

theorem pv_of_gt {i j : Fin n} (h : j < i) : pv i j = .inr ⟨(j, i), h⟩ := by
  simp [pv, h, not_lt.mpr h.le]

theorem pv_eq_inr_iff {i j : Fin n} (hij : i ≠ j) (p : Pair n) :
    pv i j = .inr p ↔ ((p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i)) := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  rcases lt_or_gt_of_ne hij with h | h
  · rw [pv_of_lt h]
    simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact absurd (lt_trans hab h) (lt_irrefl _)
  · rw [pv_of_gt h]
    simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd (lt_trans hab h) (lt_irrefl _)
      · exact ⟨rfl, rfl⟩

theorem e_pv_inl {i j : Fin n} (hij : i ≠ j) (k : Fin n) : e (pv i j) (.inl k) = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · simp [pv_of_lt h, e]
  · simp [pv_of_gt h, e]

theorem e_pv_inr {i j : Fin n} (hij : i ≠ j) (p : Pair n) :
    e (pv i j) (.inr p) = if (p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i) then 1 else 0 := by
  unfold e; rw [Pi.single_apply]
  by_cases hc : (p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i)
  · rw [ite_eq_left ((pv_eq_inr_iff hij p).2 hc).symm, ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc ((pv_eq_inr_iff hij p).1 h.symm)), ite_eq_right hc]

/-- y_{ij} − x_i − x_j + 1（順序を問わない McCormick の 3 本目） -/
def m3F (i j : Fin n) : Form n := (e (pv i j) - e (.inl i) - e (.inl j), 1)

theorem derivable_m3F {i j : Fin n} (hij : i ≠ j) : Derivable (m3F i j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · refine (Derivable.ax (.m3 ⟨(i, j), h⟩)).congr ?_
    simp [m3F, axF, pv_of_lt h]
  · refine (Derivable.ax (.m3 ⟨(j, i), h⟩)).congr ?_
    simp only [m3F, axF, pv_of_gt h]
    rw [sub_right_comm]

/-- Σ_{j ≠ i} c_j (y_{ij} − x_i − x_j + 1) -/
def sM3 (c : Fin n → ℕ) (i : Fin n) : Form n := ∑ j ∈ Finset.univ.erase i, c j • m3F i j

theorem sM3_snd (c : Fin n → ℕ) (i : Fin n) :
    (sM3 c i).2 = ∑ j ∈ Finset.univ.erase i, (c j : ℤ) := by
  simp [sM3, m3F, Prod.snd_sum]

theorem sM3_inl (c : Fin n → ℕ) (i k : Fin n) : (sM3 c i).1 (.inl k) =
    if k = i then -∑ j ∈ Finset.univ.erase i, (c j : ℤ) else -(c k : ℤ) := by
  simp only [sM3, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, m3F,
    Pi.sub_apply]
  rw [Finset.sum_congr rfl (fun j hj => by
    rw [e_pv_inl (Finset.ne_of_mem_erase hj).symm k])]
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_left rfl, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≠ k := Finset.ne_of_mem_erase hj
    simp [e, Pi.single_apply, hj'.symm]
  · rw [ite_eq_right hk]
    have hkmem : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single_of_mem k hkmem]
    · simp [e, Pi.single_apply, hk]
    · intro j _ hjk
      simp [e, Pi.single_apply, hk, Ne.symm hjk]

theorem sM3_inr (c : Fin n → ℕ) (i : Fin n) (p : Pair n) : (sM3 c i).1 (.inr p) =
    if p.1.1 = i then (c p.1.2 : ℤ) else if p.1.2 = i then (c p.1.1 : ℤ) else 0 := by
  simp only [sM3, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, m3F,
    Pi.sub_apply]
  have he : ∀ k : Fin n, e (.inl k) (.inr p) = (0 : ℤ) := fun k => by simp [e]
  simp only [he, sub_zero]
  rw [Finset.sum_congr rfl (fun j hj => by
    rw [e_pv_inr (Finset.ne_of_mem_erase hj).symm p])]
  have hp := p.2
  split_ifs with h1 h2
  · have hne : p.1.2 ≠ i := (h1 ▸ hp).ne'
    rw [Finset.sum_eq_single_of_mem p.1.2 (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)]
    · simp [h1]
    · intro j _ hj
      have : ¬((p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i)) := by
        rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact hj h.symm
        · exact hne h
      simp [this]
  · rw [Finset.sum_eq_single_of_mem p.1.1 (Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩)]
    · simp [h2]
    · intro j _ hj
      have : ¬((p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i)) := by
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact h1 h
        · exact hj h.symm
      simp [this]
  · refine Finset.sum_eq_zero (fun j _ => ?_)
    have : ¬((p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i)) := by
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact h1 h
      · exact h2 h
    simp [this]

/-! ### 帰納法の 1 段：変数 i（重み m）を足す -/

theorem le_update (w' : Fin n → ℕ) (i : Fin n) (m : ℕ) (h0 : w' i = 0) (j : Fin n) :
    w' j ≤ Function.update w' i m j := by
  by_cases h : j = i
  · subst h; simp [h0]
  · simp [Function.update_apply, h]

/-- **帰納法の 1 段**：重み w'（w'_i = 0）で全ての T_a が導出可能なら、
w'_i を m に変えた重みでも全ての T_a が導出可能 -/
theorem lemmaC_step (w' : Fin n → ℕ) (i : Fin n) (m : ℕ) (h0 : w' i = 0)
    (IH : ∀ a : ℤ, Derivable (Tf w' a)) (a : ℤ) :
    Derivable (Tf (Function.update w' i m) a) := by
  set w := Function.update w' i m with hw
  have hwi : w i = m := by simp [hw]
  have hwj : ∀ j, j ≠ i → w j = w' j := fun j hj => by simp [hw, Function.update_apply, hj]
  rcases le_or_gt a 0 with ha | ha
  · exact derivable_Tf_of_nonpos i w ha
  set G := Tf w a with hG
  -- x_i = 0 の側：G + β x_i = T_a(w') + （非負の式）、β = a m
  set β : ℕ := (a * m).toNat with hβdef
  have hβ : (β : ℤ) = a * m := Int.toNat_of_nonneg (by positivity)
  have h1 : Derivable (G + β • xF i) := by
    have hN : Derivable (G + β • xF i - Tf w' a) := by
      refine derivable_nonneg i _ (fun v => ?_) ?_
      · cases v with
        | inl k =>
          simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Pi.sub_apply, Pi.add_apply,
            Pi.smul_apply, hG, Tf, Sum.elim_inl, xF, axF]
          simp only [nsmul_eq_mul, e, Pi.single_apply, Sum.inl.injEq]
          by_cases hk : k = i
          · subst hk
            rw [hwi, h0, hβ]
            simp only [ite_true, mul_one, Nat.cast_zero, mul_zero, sub_zero]
            have : c2 0 = 0 := by decide
            rw [this]; linarith [c2_nonneg (m : ℤ)]
          · rw [hwj k hk, ite_eq_right hk]; simp
        | inr p =>
          simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Pi.sub_apply, Pi.add_apply,
            Pi.smul_apply, hG, Tf, Sum.elim_inr, xF, axF]
          simp only [nsmul_eq_mul, e, Pi.single_apply, reduceCtorEq, ite_false, mul_zero,
            add_zero, sub_nonneg]
          exact_mod_cast Nat.mul_le_mul (le_update w' i m h0 _) (le_update w' i m h0 _)
      · simp [hG, Tf, xF, axF]
    exact (Derivable.add (IH a) hN).congr (by rw [add_comm, sub_add_cancel])
  -- x_i = 1 の側：H := T_{a−m}(w') + m Σ_{j≠i} w'_j (y_{ij} − x_i − x_j + 1) = G + α(1 − x_i)
  set s' : ℤ := ∑ j ∈ Finset.univ.erase i, (w' j : ℤ) with hs'
  set α : ℤ := m * s' + c2 m - a * m with hα
  set H := Tf w' (a - m) + sM3 (fun j => m * w' j) i with hH
  have hHd : Derivable H :=
    derivable_add_sum _ _ (IH (a - m))
      (fun j hj => Derivable.smul _ (derivable_m3F (Finset.ne_of_mem_erase hj).symm))
  have hsum : ∑ j ∈ Finset.univ.erase i, (((m * w' j : ℕ)) : ℤ) = m * s' := by
    rw [hs', Finset.mul_sum]; push_cast; rfl
  have hH1 : ∀ v, H.1 v = G.1 v - α * e (.inl i) v := by
    intro v
    cases v with
    | inl k =>
      simp only [hH, hG, Prod.fst_add, Pi.add_apply, sM3_inl, Tf, Sum.elim_inl, e,
        Pi.single_apply, Sum.inl.injEq]
      by_cases hk : k = i
      · subst hk
        rw [ite_eq_left rfl, ite_eq_left rfl, hsum, hwi, h0]
        have : c2 0 = 0 := by decide
        simp only [Nat.cast_zero, this, mul_zero, sub_zero, zero_add, mul_one, hα]
        ring
      · rw [ite_eq_right hk, ite_eq_right hk, hwj k hk]
        push_cast; ring
    | inr p =>
      simp only [hH, hG, Prod.fst_add, Pi.add_apply, sM3_inr, Tf, Sum.elim_inr, e,
        Pi.single_apply, reduceCtorEq, ite_false, mul_zero, sub_zero]
      have hp := p.2
      split_ifs with q1 q2
      · have hne : p.1.2 ≠ i := (q1 ▸ hp).ne'
        rw [q1, h0, hwi, hwj _ hne]; push_cast; ring
      · have hne : p.1.1 ≠ i := q1
        rw [q2, h0, hwi, hwj _ hne]; push_cast; ring
      · rw [hwj _ q1, hwj _ q2]; ring
  have hH2 : H.2 = G.2 + α := by
    simp only [hH, hG, Prod.snd_add, sM3_snd, Tf, hsum, hα]
    have key : 2 * c2 (a - m + 1) = 2 * c2 (a + 1) + 2 * c2 m - 2 * (a * m) := by
      rw [two_mul_c2, two_mul_c2, two_mul_c2]; ring
    linarith
  rcases le_or_gt 0 α with hα0 | hα0
  · -- α ≥ 0：H = G + α(1 − x_i)、補題 S
    have h2 : Derivable (G + α.toNat • hF i) := by
      refine hHd.congr (Prod.ext (funext fun v => ?_) ?_)
      · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, hF, axF,
          Pi.neg_apply, hH1 v]
        simp only [nsmul_eq_mul, Int.toNat_of_nonneg hα0]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, hF, axF, hH2]
        simp only [nsmul_eq_mul, Int.toNat_of_nonneg hα0]; ring
    exact lemmaS G i β α.toNat h1 h2
  · -- α < 0：G = H + (−α)(1 − x_i)
    refine (Derivable.add hHd (Derivable.smul (-α).toNat (Derivable.ax (.hi i)))).congr
      (Prod.ext (funext fun v => ?_) ?_)
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, axF, Pi.neg_apply,
        hH1 v]
      simp only [nsmul_eq_mul, Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ -α)]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, axF, hH2]
      simp only [nsmul_eq_mul, Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ -α)]; ring

/-- 重みを S の上に制限したもの（S の外は 0）で、全ての T_a が導出可能 -/
theorem lemmaC_restrict (i0 : Fin n) (u : Fin n → ℕ) (S : Finset (Fin n)) :
    ∀ a : ℤ, Derivable (Tf (fun j => if j ∈ S then u j else 0) a) := by
  induction S using Finset.induction_on with
  | empty =>
    intro a
    refine derivable_nonneg i0 _ (fun v => ?_) (c2_nonneg _)
    have : c2 0 = 0 := by decide
    cases v <;> simp [Tf, this]
  | insert i S hi ih =>
    have hw : (fun j => if j ∈ insert i S then u j else 0) =
        Function.update (fun j => if j ∈ S then u j else 0) i (u i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_apply, hj, Finset.mem_insert]
    intro a
    rw [hw]
    exact lemmaC_step _ i (u i) (by simp [hi]) ih a

/-- **補題 C（クリーク不等式）**：n ≥ 1、重み u : Fin n → ℕ、全ての整数 a で
T_a：Σ_{i<j} u_i u_j y_{ij} + Σ_i (C(u_i, 2) − a u_i) x_i + C(a+1, 2) ≥ 0 は CP で導出可能 -/
theorem lemmaC (hn : 0 < n) (u : Fin n → ℕ) (a : ℤ) : Derivable (Tf u a) := by
  have := lemmaC_restrict ⟨0, hn⟩ u Finset.univ a
  simpa using this

end LemmaC
