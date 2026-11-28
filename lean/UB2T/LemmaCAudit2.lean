/-
著者：avaava791。2026-11-27 20:22 JST、Claude Code（Opus 5.5）、監査役（この形式化を書いていない担当）。
LemmaC・LemmaCS・LemmaCGen・LemmaCCert・LemmaCSmall（補題 S・補題 C）の監査で足した材料。
結果の記録は docs/lean_audit.md の節「補題 S・C（SatLean/SatLean/LemmaC*.lean）の監査」。
既存のファイルは書き換えない。native_decide は使わない（decide と decide +kernel だけ）。
-/
import UB2T.LemmaCSmall

namespace LemmaC.Audit2

open LemmaC

/-- 0/1 の値 -/
def bv (b : Bool) : ℤ := if b then 1 else 0

/-! ### 1. 定義の検算（手計算と照合） -/

/-- u = (3, 2)：C(u_i, 2) が 3 と 1 で、0/1 でない重みの係数を確かめる -/
def u32 : Fin 2 → ℕ := ![3, 2]

/-- u = (3, 2, 1) -/
def u321 : Fin 3 → ℕ := ![3, 2, 1]

-- 手計算：K = 3x_0 + 2x_1、K² = 9x_0 + 4x_1 + 12y_{01}（x² = x）。
-- T_2 = (K² − 5K + 6)/2 = −3x_0 − 3x_1 + 6y_{01} + 3。Tf の係数（C(3,2) − 2·3 = −3、C(2,2) − 2·2 = −3、3·2 = 6、C(3,2) = 3）と一致
theorem Tf_u32_2 : (Tf u32 2).1 (.inl 0) = -3 ∧ (Tf u32 2).1 (.inl 1) = -3 ∧
    (Tf u32 2).1 (.inr (pr 0 1)) = 6 ∧ (Tf u32 2).2 = 3 := by decide +kernel

-- 負の a：T_{−1} = (K + 1)K/2 = (K² + K)/2 = 6x_0 + 3x_1 + 6y_{01}、定数 C(0, 2) = 0
theorem Tf_u32_neg1 : (Tf u32 (-1)).1 (.inl 0) = 6 ∧ (Tf u32 (-1)).1 (.inl 1) = 3 ∧
    (Tf u32 (-1)).1 (.inr (pr 0 1)) = 6 ∧ (Tf u32 (-1)).2 = 0 := by decide +kernel

-- 0/1 の全ての点と 0 ≤ a ≤ 5 で、T_a の値 = (K − a)(K − a − 1)/2（K = 3x_0 + 2x_1）
theorem ev_Tf_u32 : ∀ b0 b1 : Bool, ∀ a : Fin 6,
    ev (Tf u32 a) (pt ![bv b0, bv b1]) =
      ((3 * bv b0 + 2 * bv b1 - a) * (3 * bv b0 + 2 * bv b1 - a - 1)) / 2 := by
  decide +kernel

-- 負の a（a = −1, −2, −3）でも同じ
theorem ev_Tf_u32_neg : ∀ b0 b1 : Bool, ∀ a : Fin 3,
    ev (Tf u32 (-(a : ℤ) - 1)) (pt ![bv b0, bv b1]) =
      ((3 * bv b0 + 2 * bv b1 + a + 1) * (3 * bv b0 + 2 * bv b1 + a)) / 2 := by
  decide +kernel

-- P = C(K, 2)、K の値（u = (3, 2, 1)、全ての 0/1 点）
theorem ev_Pf_Kf_u321 : ∀ b0 b1 b2 : Bool,
    ev (Pf u321) (pt ![bv b0, bv b1, bv b2]) =
      ((3 * bv b0 + 2 * bv b1 + bv b2) * (3 * bv b0 + 2 * bv b1 + bv b2 - 1)) / 2 ∧
    ev (Kf u321) (pt ![bv b0, bv b1, bv b2]) = 3 * bv b0 + 2 * bv b1 + bv b2 := by
  decide +kernel

-- 対の変数は i < j の対だけ（n = 3 で 3 個、n = 4 で 6 個）。変数は n + C(n, 2) 個
theorem card_pair_var : Fintype.card (Pair 3) = 3 ∧ Fintype.card (Pair 4) = 6 ∧
    Fintype.card (Var 3) = 6 ∧ Fintype.card (Var 4) = 10 := by decide

-- 公理の式の係数（n = 2、対 (0, 1)）：McCormick の 4 本と箱の 2 本
theorem axF_coeffs :
    axF (.m1 (pr 0 1) : Ax 2) = (e (.inl 0) - e (.inr (pr 0 1)), 0) ∧
    axF (.m2 (pr 0 1) : Ax 2) = (e (.inl 1) - e (.inr (pr 0 1)), 0) ∧
    axF (.m3 (pr 0 1) : Ax 2) = (e (.inr (pr 0 1)) - e (.inl 0) - e (.inl 1), 1) ∧
    axF (.m0 (pr 0 1) : Ax 2) = (e (.inr (pr 0 1)), 0) ∧
    axF (.lo 0 : Ax 2) = (e (.inl 0), 0) ∧ axF (.hi 0 : Ax 2) = (-e (.inl 0), 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- 公理の値を全ての 0/1 点で（y = x_0 x_1）：x_0(1 − x_1)、(1 − x_0)x_1、(1 − x_0)(1 − x_1)、x_0 x_1
theorem ev_axF_bool : ∀ b0 b1 : Bool,
    ev (axF (.m1 (pr 0 1) : Ax 2)) (pt ![bv b0, bv b1]) = bv b0 * (1 - bv b1) ∧
    ev (axF (.m2 (pr 0 1) : Ax 2)) (pt ![bv b0, bv b1]) = (1 - bv b0) * bv b1 ∧
    ev (axF (.m3 (pr 0 1) : Ax 2)) (pt ![bv b0, bv b1]) = (1 - bv b0) * (1 - bv b1) ∧
    ev (axF (.m0 (pr 0 1) : Ax 2)) (pt ![bv b0, bv b1]) = bv b0 * bv b1 := by
  decide +kernel

-- Int の / は g > 0 で床関数（全ての k, g）
theorem ediv_is_floor (k g : ℤ) (hg : 0 < g) : k / g * g ≤ k ∧ k < (k / g + 1) * g :=
  ⟨Int.ediv_mul_le k hg.ne', Int.lt_ediv_add_one_mul_self k hg⟩

/-! ### 2. 空虚でないこと -/

/-- 0/1 の点はどの n にもある（soundness の仮定 IsBool は満たせる） -/
theorem isBool_exists (n : ℕ) : ∃ x : Fin n → ℤ, IsBool x := ⟨fun _ => 0, fun _ => Or.inl rfl⟩

/-- 0/1 の点で負になる式は導出できない（soundness の対偶） -/
theorem not_derivable_of_neg {n : ℕ} {F : Form n} (x : Fin n → ℤ) (hx : IsBool x)
    (h : ev F (pt x) < 0) : ¬ Derivable F :=
  fun hF => absurd (soundness hF x hx) (not_le.mpr h)

/-- どの n でも −1 ≥ 0 は導出できない（Derivable は全ての式ではない） -/
theorem not_derivable_neg_one (n : ℕ) : ¬ Derivable (((0 : Var n → ℤ), -1) : Form n) :=
  not_derivable_of_neg (fun _ => 0) (fun _ => Or.inl rfl) (by simp [ev])

/-- McCormick の逆向き y_{01} ≥ x_0 は導出できない（x = (1, 0)） -/
theorem not_derivable_rev_mccormick :
    ¬ Derivable ((e (.inr (pr 0 1)) - e (.inl 0), 0) : Form 2) :=
  not_derivable_of_neg ![1, 0] (by unfold IsBool; decide) (by decide +kernel)

/-- y_{01} ≥ x_0 + x_1（強すぎる式）も導出できない（x = (1, 0)） -/
theorem not_derivable_strong :
    ¬ Derivable ((e (.inr (pr 0 1)) - e (.inl 0) - e (.inl 1), 0) : Form 2) :=
  not_derivable_of_neg ![1, 0] (by unfold IsBool; decide) (by decide +kernel)

/-- T_a は締まっている：定数を 1 減らした T_a − 1 は導出できない（u = (2,1,1)、a = 0..4 の全て。
K = a となる 0/1 点で T_a = 0）。Tf が T_a より弱い式になっていないことの確認 -/
theorem Tf_tight_211 :
    ¬ Derivable (Tf u_211 0 - ((0 : Var 3 → ℤ), 1)) ∧
    ¬ Derivable (Tf u_211 1 - ((0 : Var 3 → ℤ), 1)) ∧
    ¬ Derivable (Tf u_211 2 - ((0 : Var 3 → ℤ), 1)) ∧
    ¬ Derivable (Tf u_211 3 - ((0 : Var 3 → ℤ), 1)) ∧
    ¬ Derivable (Tf u_211 4 - ((0 : Var 3 → ℤ), 1)) :=
  ⟨not_derivable_of_neg ![0, 0, 0] (by unfold IsBool; decide) (by decide +kernel),
   not_derivable_of_neg ![0, 1, 0] (by unfold IsBool; decide) (by decide +kernel),
   not_derivable_of_neg ![1, 0, 0] (by unfold IsBool; decide) (by decide +kernel),
   not_derivable_of_neg ![1, 1, 0] (by unfold IsBool; decide) (by decide +kernel),
   not_derivable_of_neg ![1, 1, 1] (by unfold IsBool; decide) (by decide +kernel)⟩

/-- lemmaC と soundness を合わせた系（仮定 0 < n、IsBool を満たす例がある） -/
theorem lemmaC_sound {n : ℕ} (hn : 0 < n) (u : Fin n → ℕ) (a : ℤ) (x : Fin n → ℤ) (hx : IsBool x) :
    0 ≤ ev (Tf u a) (pt x) := soundness (lemmaC hn u a) x hx

example : 0 ≤ ev (Tf u32 2) (pt ![1, 0]) := lemmaC_sound (by decide) _ _ _ (by unfold IsBool; decide)

/-! ### 3. 仮定・規則を外すと結論が出ない（偽になる）例 -/

/-! #### 3a. 除算の規則を外すと T_a は出ない（除算が実際に効いている） -/

/-- 除算なしの体系（公理・足し算・非負の整数倍だけ） -/
inductive DerivNoDiv {n : ℕ} : Form n → Prop
  | ax (a : Ax n) : DerivNoDiv (axF a)
  | add {F G : Form n} : DerivNoDiv F → DerivNoDiv G → DerivNoDiv (F + G)
  | smul {F : Form n} (m : ℕ) : DerivNoDiv F → DerivNoDiv (m • F)

/-- 分数の点 x_i = 1/2、y_{ij} = 0 を 2 倍した点（x は 1、y は 0、定数は 2 倍） -/
def hp {n : ℕ} : Var n → ℤ
  | .inl _ => 1
  | .inr _ => 0

/-- 2·（その分数の点での値） -/
def ev2 {n : ℕ} (F : Form n) : ℤ := ev F hp + F.2

theorem ev2_add {n : ℕ} (F G : Form n) : ev2 (F + G) = ev2 F + ev2 G := by
  simp only [ev2, ev_add, Prod.snd_add]; ring

theorem ev2_smul {n : ℕ} (m : ℕ) (F : Form n) : ev2 (m • F) = m * ev2 F := by
  simp only [ev2, ev_smul, Prod.smul_snd, nsmul_eq_mul]; ring

/-- 公理は全てその分数の点で成り立つ（McCormick の LP の点） -/
theorem ev2_ax {n : ℕ} (a : Ax n) : 0 ≤ ev2 (axF a) := by
  unfold ev2; rw [ev_axF]
  cases a <;> simp [axF, hp]

theorem ev2_nonneg_of_noDiv {n : ℕ} {F : Form n} (h : DerivNoDiv F) : 0 ≤ ev2 F := by
  induction h with
  | ax a => exact ev2_ax a
  | add _ _ ih1 ih2 => rw [ev2_add]; linarith
  | smul m _ ih => rw [ev2_smul]; exact mul_nonneg (by positivity) ih

/-- u = (1,1,1) の T_1：y_{01} + y_{02} + y_{12} − x_0 − x_1 − x_2 + 1 ≥ 0 は、除算なしでは導出できない
（分数の点で −1/2）。一方 `T_111_1` で（除算つきの）CP では導出可能 -/
theorem T_111_1_not_noDiv : ¬ DerivNoDiv (Tf u_111 1) := by
  intro h
  have := ev2_nonneg_of_noDiv h
  revert this; decide +kernel

example : Derivable (Tf u_111 1) ∧ ¬ DerivNoDiv (Tf u_111 1) := ⟨T_111_1, T_111_1_not_noDiv⟩

/-- 一般の lemmaC からも：u = (1,1,1) の T_1 は Derivable だが DerivNoDiv ではない -/
example : Derivable (Tf (![1, 1, 1] : Fin 3 → ℕ) 1) ∧ ¬ DerivNoDiv (Tf (![1, 1, 1] : Fin 3 → ℕ) 1) :=
  ⟨lemmaC (by decide) _ _, T_111_1_not_noDiv⟩

/-! #### 3b. 除算の条件 g > 0 を外すと健全でない -/

-- 1 − x_0 ≥ 0（公理）を g = −1 で「割る」と x_0 − 1 ≥ 0（全ての係数は −1 で割り切れる）。x_0 = 0 で偽
example : Derivable (hF (0 : Fin 1)) ∧ (∀ v, (-1 : ℤ) ∣ (hF (0 : Fin 1)).1 v) ∧
    ev (divF (-1) (hF (0 : Fin 1))) (pt ![0]) = -1 :=
  ⟨Derivable.ax _, fun _ => neg_dvd.mpr (one_dvd _), by decide +kernel⟩

/-! #### 3c. 定数の切り捨て（床）は健全な範囲で最も強い -/

/-- F = 2(1 − x_0) + 1 = −2x_0 + 3 ≥ 0 は導出可能、2 で割ると −x_0 + ⌊3/2⌋ = −x_0 + 1 ≥ 0 -/
def Fc : Form 1 := (-(2 • e (.inl 0)), 3)

theorem Fc_derivable : Derivable Fc := by
  refine (Derivable.add (Derivable.smul 2 (Derivable.ax (.hi 0))) (derivable_one 0)).congr ?_
  refine Prod.ext (funext fun v => ?_) ?_ <;> simp [Fc, axF]

theorem divFc : Derivable (divF 2 Fc) ∧ divF 2 Fc = (-e (.inl 0), 1) := by
  have hd : ∀ v, (2 : ℤ) ∣ Fc.1 v := fun v => ⟨-(e (.inl 0) v), by simp [Fc]⟩
  refine ⟨Derivable.div 2 (by decide) hd Fc_derivable, ?_⟩
  refine Prod.ext (funext fun v => ?_) ?_
  · simp only [divF, Fc, Pi.neg_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast; omega
  · decide

-- 床で得た定数 1 は 1 つでも下げると偽（x_0 = 1 で −1）：切り捨ての向きは正しく、しかも最も強い
example : ¬ Derivable ((-e (.inl 0), 0) : Form 1) :=
  not_derivable_of_neg ![1] (by unfold IsBool; decide) (by decide +kernel)

/-! #### 3d. 補題 S の 1 つ目の前提も要る（作った担当は 2 つ目の前提の例を示した） -/

/-- A = x_0 − 1（x_0 = 0 で偽）。A + 1·(1 − x_0) = 0 は導出可能 -/
def AS1 : Form 1 := (e (.inl 0), -1)

example : Derivable (AS1 + 1 • hF 0) := by
  refine (Derivable.smul 0 (Derivable.ax (.lo 0))).congr ?_
  refine Prod.ext (funext fun v => ?_) ?_ <;> simp [AS1, axF]

example : ¬ Derivable AS1 := not_derivable_of_neg ![0] (by unfold IsBool; decide) (by decide +kernel)

/-! #### 3e. 補題 S の 1 回の Round の式（§3 の証明の式と同じ係数） -/

-- §3：(α+β−1)(A + αx) + (A + β(1−x)) = (α+β)(A + (α−1)x) + β。α = 3、β = 2、A = y_{01} − x_1 の例で
-- c = 4、d = 1、g = 5 の Round が A + 2x_0 を与える（round_lo の a = 2、β = 2）
example : Round ((e (.inr (pr 0 1)) - e (.inl 1), 0) + (3 : ℕ) • xF (0 : Fin 2))
    ((e (.inr (pr 0 1)) - e (.inl 1), 0) + (2 : ℕ) • hF 0)
    ((e (.inr (pr 0 1)) - e (.inl 1), 0) + (2 : ℕ) • xF 0) :=
  ⟨4, 1, 5, by decide, by decide +kernel, by decide +kernel⟩

end LemmaC.Audit2

/-! ### 4. 使っている公理（作った担当の定理と、この監査の定理） -/
#print axioms LemmaC.soundness
#print axioms LemmaC.ev_divF_nonneg
#print axioms LemmaC.lemmaS
#print axioms LemmaC.lemmaS_rounds
#print axioms LemmaC.lemmaC
#print axioms LemmaC.lemmaC_step
#print axioms LemmaC.lemmaC_restrict
#print axioms LemmaC.derivable_of_check
#print axioms LemmaC.checkAll_sound
#print axioms LemmaC.derivable_of_certOK
#print axioms LemmaC.cert_11_ok
#print axioms LemmaC.cert_111_ok
#print axioms LemmaC.cert_211_ok
#print axioms LemmaC.cert_1111_ok
#print axioms LemmaC.T_11_0
#print axioms LemmaC.T_11_1
#print axioms LemmaC.T_11_2
#print axioms LemmaC.T_111_0
#print axioms LemmaC.T_111_1
#print axioms LemmaC.T_111_2
#print axioms LemmaC.T_111_3
#print axioms LemmaC.T_211_0
#print axioms LemmaC.T_211_1
#print axioms LemmaC.T_211_2
#print axioms LemmaC.T_211_3
#print axioms LemmaC.T_211_4
#print axioms LemmaC.T_1111_0
#print axioms LemmaC.T_1111_1
#print axioms LemmaC.T_1111_2
#print axioms LemmaC.T_1111_3
#print axioms LemmaC.T_1111_4
#print axioms LemmaC.Audit2.Tf_u32_2
#print axioms LemmaC.Audit2.Tf_u32_neg1
#print axioms LemmaC.Audit2.ev_Tf_u32
#print axioms LemmaC.Audit2.ev_Tf_u32_neg
#print axioms LemmaC.Audit2.ev_Pf_Kf_u321
#print axioms LemmaC.Audit2.card_pair_var
#print axioms LemmaC.Audit2.axF_coeffs
#print axioms LemmaC.Audit2.ev_axF_bool
#print axioms LemmaC.Audit2.ediv_is_floor
#print axioms LemmaC.Audit2.isBool_exists
#print axioms LemmaC.Audit2.not_derivable_of_neg
#print axioms LemmaC.Audit2.not_derivable_neg_one
#print axioms LemmaC.Audit2.not_derivable_rev_mccormick
#print axioms LemmaC.Audit2.not_derivable_strong
#print axioms LemmaC.Audit2.Tf_tight_211
#print axioms LemmaC.Audit2.lemmaC_sound
#print axioms LemmaC.Audit2.ev2_ax
#print axioms LemmaC.Audit2.ev2_nonneg_of_noDiv
#print axioms LemmaC.Audit2.T_111_1_not_noDiv
#print axioms LemmaC.Audit2.Fc_derivable
#print axioms LemmaC.Audit2.divFc
