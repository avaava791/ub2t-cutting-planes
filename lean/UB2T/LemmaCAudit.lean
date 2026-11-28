/-
著者：avaava791。2026-11-27 20:14 JST、Claude Code（Opus 5.5）、第28版 N2。
LemmaC・LemmaCS・LemmaCGen・LemmaCCert・LemmaCSmall の監査の材料
（CLAUDE.md「Lean での形式化の監査」）：仮定の非空性、定義の検算、仮定を外したときの反例、#print axioms。
-/
import UB2T.LemmaCSmall

namespace LemmaC

/-! ### 定義の検算 -/

-- C(m, 2) の値
example : c2 0 = 0 ∧ c2 1 = 0 ∧ c2 2 = 1 ∧ c2 3 = 3 ∧ c2 5 = 10 ∧ c2 (-1) = 1 ∧ c2 (-2) = 3 := by
  decide

-- 除算の定数は切り捨て（g > 0 で Int の / は床関数）
example : (-1 : ℤ) / 2 = -1 ∧ (3 : ℤ) / 2 = 1 ∧ (-4 : ℤ) / 2 = -2 ∧ (0 : ℤ) / 5 = 0 := by decide

/-- 0/1 の値 -/
def bv (b : Bool) : ℤ := if b then 1 else 0

-- 全ての 0/1 点で T_a の値が (K − a)(K − a − 1)/2（K = 2x_0 + x_1 + x_2、u = (2,1,1)）
example : ∀ b0 b1 b2 : Bool, ∀ a : Fin 5,
    ev (Tf u_211 a) (pt ![bv b0, bv b1, bv b2]) =
      ((2 * bv b0 + bv b1 + bv b2 - a) * (2 * bv b0 + bv b1 + bv b2 - a - 1)) / 2 := by
  decide +kernel

-- 同じく u = (1,1,1,1)、K = x_0 + x_1 + x_2 + x_3
example : ∀ b0 b1 b2 b3 : Bool, ∀ a : Fin 5,
    ev (Tf u_1111 a) (pt ![bv b0, bv b1, bv b2, bv b3]) =
      ((bv b0 + bv b1 + bv b2 + bv b3 - a) * (bv b0 + bv b1 + bv b2 + bv b3 - a - 1)) / 2 := by
  decide +kernel

-- 公理の値（y_{01} = x_0 x_1）：McCormick の 3 本目は (1 − x_0)(1 − x_1)
example : ∀ b0 b1 : Bool,
    ev (axF (.m3 (pr 0 1))) (pt ![bv b0, bv b1]) = (1 - bv b0) * (1 - bv b1) := by
  decide +kernel

-- 点 pt の y の値は積
example : pt ![(1 : ℤ), 0, 1] (pv 0 2) = 1 ∧ pt ![(1 : ℤ), 0, 1] (pv 1 2) = 0 := by decide

/-! ### 健全性が空虚でないこと：導出できない式がある -/

/-- x_0 − 1 ≥ 0 は導出できない（x_0 = 0 で偽） -/
theorem not_derivable_x_sub_one : ¬ Derivable ((e (.inl 0), -1) : Form 1) := by
  intro h
  have := soundness h ![0] (by unfold IsBool; decide)
  revert this; decide +kernel

/-! ### 仮定の非空性 -/

-- soundness の仮定（導出可能な行と 0/1 点）を満たす例
example : 0 ≤ ev (Tf u_1111 2) (pt ![1, 1, 0, 1]) :=
  soundness T_1111_2 _ (by unfold IsBool; decide)

/-- 補題 S の前提を満たす例：A = x_1 − x_0 + 1、i = 0、α = 1、β = 2。
A + x_0 = x_1 + 1、A + 2(1 − x_0) = x_1 + 3(1 − x_0) はどちらも導出可能 -/
def AS : Form 2 := (e (.inl 1) - e (.inl 0), 1)

theorem AS_prem1 : Derivable (AS + 1 • xF 0) := by
  refine (Derivable.add (Derivable.ax (.lo 1)) (derivable_one 0)).congr ?_
  refine Prod.ext (funext fun v => ?_) ?_ <;> simp [AS, axF]

theorem AS_prem2 : Derivable (AS + 2 • hF 0) := by
  refine (Derivable.add (Derivable.ax (.lo 1)) (Derivable.smul 3 (Derivable.ax (.hi 0)))).congr ?_
  refine Prod.ext (funext fun v => ?_) ?_ <;> simp [AS, axF] <;> ring

example : Derivable AS := lemmaS AS 0 1 2 AS_prem1 AS_prem2

-- 回数つきの形：α = 1 ≤ β = 2 なので min = 1 回
example : Rounds (AS + 2 • hF 0) 1 (AS + 1 • xF 0) AS :=
  (lemmaS_rounds AS 0 1 2).1 (by decide)

-- lemmaC の仮定（0 < n）を満たす例と、§3 の表の重み
example : Derivable (Tf ![3, 3, 2, 1, 4] 7) := lemmaC (by decide) _ _
example : Derivable (Tf ![2, 1, 1] 3) := lemmaC (by decide) _ _

-- 一般の lemmaC と具体的な証明書は同じ式を導く（同じ Tf）
example : Derivable (Tf u_211 3) := T_211_3

/-! ### 仮定を外すと偽になる例 -/

/-- n = 0（変数なし）では公理が無いので、何も導出できない（T_1 = 1 ≥ 0 も）。lemmaC の 0 < n は要る -/
theorem nothing_derivable_n0 (F : Form 0) : ¬ Derivable F := by
  intro h
  induction h with
  | ax a => cases a with
    | lo i => exact i.elim0
    | hi i => exact i.elim0
    | m1 p => exact p.1.1.elim0
    | m2 p => exact p.1.1.elim0
    | m3 p => exact p.1.1.elim0
    | m0 p => exact p.1.1.elim0
  | add _ _ ih _ => exact ih
  | smul _ _ ih => exact ih
  | div _ _ _ _ ih => exact ih

example : ¬ Derivable (Tf (n := 0) (fun _ => 0) 1) := nothing_derivable_n0 _

/-- 除算の「全ての係数が割り切れる」を外すと健全でない：F = 2x_1 − x_0 + 1 ≥ 0 は全ての 0/1 点で正しいが、
係数も 2 で（床で）割った x_1 − x_0 ≥ 0 は x = (1, 0) で偽 -/
def Fdiv : Form 2 := (2 • e (.inl 1) - e (.inl 0), 1)

example : ∀ b0 b1 : Bool, 0 ≤ ev Fdiv (pt ![bv b0, bv b1]) := by decide +kernel
example : ¬ (∀ v, (2 : ℤ) ∣ Fdiv.1 v) := fun h => by have := h (.inl 0); revert this; decide +kernel
example : ev (divF 2 Fdiv) (pt ![1, 0]) = -1 := by decide +kernel

/-- 補題 S の 2 つ目の前提は要る：A = −x_0 は偽（x_0 = 1）だが、A + x_0 = 0 は導出可能 -/
def AS0 : Form 1 := (-e (.inl 0), 0)

example : Derivable (AS0 + 1 • xF 0) := by
  refine (Derivable.smul 0 (Derivable.ax (.lo 0))).congr ?_
  refine Prod.ext (funext fun v => ?_) ?_ <;> simp [AS0, axF]

example : ¬ Derivable AS0 := by
  intro h
  have := soundness h ![1] (by unfold IsBool; decide)
  revert this; decide +kernel

end LemmaC

/-! ### 使っている公理 -/
#print axioms LemmaC.soundness
#print axioms LemmaC.lemmaS
#print axioms LemmaC.lemmaS_rounds
#print axioms LemmaC.lemmaC
#print axioms LemmaC.lemmaC_step
#print axioms LemmaC.derivable_of_check
#print axioms LemmaC.T_11_2
#print axioms LemmaC.T_111_3
#print axioms LemmaC.T_211_4
#print axioms LemmaC.T_1111_2
#print axioms LemmaC.not_derivable_x_sub_one
#print axioms LemmaC.nothing_derivable_n0
