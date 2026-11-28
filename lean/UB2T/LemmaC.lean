/-
著者：avaava791。2026-11-27 19:56 JST、Claude Code（Opus 5.5）、第28版 N2。
UB2_THEORY_v1 §3 の補題 S・補題 C のための CP（切除平面）の体系。
(1) 変数 x_i（i < n）と y_{ij}（i < j）の上の整数係数の 1 次式
(2) 公理：箱 0 ≤ x_i ≤ 1 と McCormick の 4 本（y ≤ x_i、y ≤ x_j、y ≥ x_i + x_j − 1、y ≥ 0）
(3) 規則：足し算、非負の整数倍、除算（全ての変数の係数が g > 0 で割り切れるとき。定数は切り捨て）
(4) 健全性：導出可能な行は、y_{ij} = x_i x_j とした全ての 0/1 点で成り立つ
(5) 派生規則（有限和、非負の係数の式）と補題 S（min(α, β) 回の「結合＋除算」）
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LemmaC

/-- 対の添字 (i, j)、i < j -/
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- 変数：左が x_i、右が y_{ij}（i < j） -/
abbrev Var (n : ℕ) := Fin n ⊕ Pair n

/-- 整数係数の 1 次式：(係数, 定数項)。行 F の意味は Σ_v F.1 v · v + F.2 ≥ 0 -/
abbrev Form (n : ℕ) := (Var n → ℤ) × ℤ

variable {n : ℕ}

/-- 変数 v の係数だけが 1 の係数ベクトル -/
def e (v : Var n) : Var n → ℤ := Pi.single v 1

/-- 公理の名前 -/
inductive Ax (n : ℕ) where
  | lo (i : Fin n)   -- x_i ≥ 0
  | hi (i : Fin n)   -- 1 − x_i ≥ 0
  | m1 (p : Pair n)  -- x_i − y_{ij} ≥ 0
  | m2 (p : Pair n)  -- x_j − y_{ij} ≥ 0
  | m3 (p : Pair n)  -- y_{ij} − x_i − x_j + 1 ≥ 0
  | m0 (p : Pair n)  -- y_{ij} ≥ 0
  deriving DecidableEq

/-- 公理の式 -/
def axF : Ax n → Form n
  | .lo i => (e (.inl i), 0)
  | .hi i => (-e (.inl i), 1)
  | .m1 p => (e (.inl p.1.1) - e (.inr p), 0)
  | .m2 p => (e (.inl p.1.2) - e (.inr p), 0)
  | .m3 p => (e (.inr p) - e (.inl p.1.1) - e (.inl p.1.2), 1)
  | .m0 p => (e (.inr p), 0)

/-- 除算：係数を g で割り、定数を g で割って切り捨てる（g > 0 では Int の / は床関数） -/
def divF (g : ℤ) (F : Form n) : Form n := (fun v => F.1 v / g, F.2 / g)

/-- CP で導出可能な行 -/
inductive Derivable : Form n → Prop
  | ax (a : Ax n) : Derivable (axF a)
  | add {F G : Form n} : Derivable F → Derivable G → Derivable (F + G)
  | smul {F : Form n} (m : ℕ) : Derivable F → Derivable (m • F)
  | div {F : Form n} (g : ℤ) : 0 < g → (∀ v, g ∣ F.1 v) → Derivable F → Derivable (divF g F)

/-! ### 意味と健全性 -/

/-- 点 x : Fin n → ℤ から全ての変数の値（y_{ij} = x_i x_j） -/
def pt (x : Fin n → ℤ) : Var n → ℤ
  | .inl i => x i
  | .inr p => x p.1.1 * x p.1.2

/-- 式の値 -/
def ev (F : Form n) (ρ : Var n → ℤ) : ℤ := ∑ v, F.1 v * ρ v + F.2

/-- 0/1 の点 -/
def IsBool (x : Fin n → ℤ) : Prop := ∀ i, x i = 0 ∨ x i = 1

theorem sum_e (v : Var n) (ρ : Var n → ℤ) : ∑ w, e v w * ρ w = ρ v := by
  simp [e, Pi.single_apply]

theorem ev_add (F G : Form n) (ρ : Var n → ℤ) : ev (F + G) ρ = ev F ρ + ev G ρ := by
  simp only [ev, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem ev_smul (m : ℕ) (F : Form n) (ρ : Var n → ℤ) : ev (m • F) ρ = m * ev F ρ := by
  simp only [ev, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul, mul_add,
    Finset.mul_sum, mul_assoc]

theorem ev_axF (a : Ax n) (ρ : Var n → ℤ) : ev (axF a) ρ =
    match a with
    | .lo i => ρ (.inl i)
    | .hi i => 1 - ρ (.inl i)
    | .m1 p => ρ (.inl p.1.1) - ρ (.inr p)
    | .m2 p => ρ (.inl p.1.2) - ρ (.inr p)
    | .m3 p => ρ (.inr p) - ρ (.inl p.1.1) - ρ (.inl p.1.2) + 1
    | .m0 p => ρ (.inr p) := by
  cases a <;> simp [ev, axF, sub_mul, neg_mul, Finset.sum_sub_distrib, sum_e]
  all_goals ring

theorem ax_sound (a : Ax n) (x : Fin n → ℤ) (hx : IsBool x) : 0 ≤ ev (axF a) (pt x) := by
  rw [ev_axF]
  cases a with
  | lo i => rcases hx i with h | h <;> simp [pt, h]
  | hi i => rcases hx i with h | h <;> simp [pt, h]
  | m1 p => rcases hx p.1.1 with h | h <;> rcases hx p.1.2 with h' | h' <;> simp [pt, h, h']
  | m2 p => rcases hx p.1.1 with h | h <;> rcases hx p.1.2 with h' | h' <;> simp [pt, h, h']
  | m3 p => rcases hx p.1.1 with h | h <;> rcases hx p.1.2 with h' | h' <;> simp [pt, h, h']
  | m0 p => rcases hx p.1.1 with h | h <;> rcases hx p.1.2 with h' | h' <;> simp [pt, h, h']

/-- 除算の健全性（整数の点ならどこでも：0/1 は要らない） -/
theorem ev_divF_nonneg (g : ℤ) (hg : 0 < g) (F : Form n) (hd : ∀ v, g ∣ F.1 v)
    (ρ : Var n → ℤ) (h : 0 ≤ ev F ρ) : 0 ≤ ev (divF g F) ρ := by
  set S := ∑ v, (F.1 v / g) * ρ v with hS
  have hF : ev F ρ = g * S + F.2 := by
    simp only [ev, hS, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by rw [← mul_assoc, Int.mul_ediv_cancel' (hd v)]
  have h1 : -S ≤ F.2 / g := by
    rw [Int.le_ediv_iff_mul_le hg]; linarith
  have : ev (divF g F) ρ = S + F.2 / g := by simp [ev, divF, hS]
  rw [this]; linarith

/-- **健全性**：導出可能な行は、y_{ij} = x_i x_j の全ての 0/1 点で成り立つ -/
theorem soundness {F : Form n} (hF : Derivable F) (x : Fin n → ℤ) (hx : IsBool x) :
    0 ≤ ev F (pt x) := by
  induction hF with
  | ax a => exact ax_sound a x hx
  | add _ _ ih1 ih2 => rw [ev_add]; linarith
  | smul m _ ih => rw [ev_smul]; exact mul_nonneg (by positivity) ih
  | div g hg hd _ ih => exact ev_divF_nonneg g hg _ hd _ ih

end LemmaC
