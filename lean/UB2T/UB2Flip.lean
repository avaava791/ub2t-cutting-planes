/-
著者：avaava791。2026-11-28 JST、Claude Code（Opus 5.5）、第31版 P2（前提 D5・D7）。
(D7 の一部) 系 C2 の「符号の置換」：x_i ↦ 1 − x_i、i を含む対の y ↦ x_j − y（(1 − x_i)x_j = x_j − x_i x_j）。
     ここで示すのは、置換が足し算・非負の整数倍と可換で、割り切れを保ち、除算（定数の切り捨て）と可換なこと（flip_add・flip_smul・flip_dvd・flip_divF）。
     「公理が公理に写る」部分（したがって導出が導出に写る主定理）は第31版では Lean にできず、紙の証明で代える（docs/chat_outputs/UB2T_proofs_C_v31.md の D7）。
(D5) 節ごとの恒等式 2z = L − Q + 6[t = 0]（σ = 2ℓ − 1、L = Σσ、Q = Σ_{i<j} σ_iσ_j）を 8 通りで。
-/
import UB2T.LemmaC
import UB2T.UB1

namespace UB2Flip
open LemmaC

variable {n : ℕ}

/-- i と k（k ≠ i）の対 -/
def pr (i k : Fin n) (h : k ≠ i) : Pair n :=
  if hik : i < k then ⟨(i, k), hik⟩ else ⟨(k, i), lt_of_le_of_ne (not_lt.mp hik) h⟩

/-- 対 p が i を含むか -/
def mem (i : Fin n) (p : Pair n) : Prop := p.1.1 = i ∨ p.1.2 = i

instance (i : Fin n) (p : Pair n) : Decidable (mem i p) := by unfold mem; infer_instance

/-- 置換 x_i ↦ 1 − x_i を式に施す -/
def flip (i : Fin n) (F : Form n) : Form n :=
  (fun v => match v with
    | .inl k => if h : k = i then -F.1 (.inl i) else F.1 (.inl k) + F.1 (.inr (pr i k h))
    | .inr p => if mem i p then -F.1 (.inr p) else F.1 (.inr p),
   F.2 + F.1 (.inl i))

/-- 意味：flip した式を点 x で評価 ＝ 元の式を x_i を 1 − x_i にした点で評価 -/
def flipPt (i : Fin n) (x : Fin n → ℤ) : Fin n → ℤ := Function.update x i (1 - x i)

theorem flip_add (i : Fin n) (F G : Form n) : flip i (F + G) = flip i F + flip i G := by
  refine Prod.ext (funext fun v => ?_) ?_
  · cases v with
    | inl k => by_cases h : k = i <;> simp [flip, h] <;> ring
    | inr p => by_cases h : mem i p <;> simp [flip, h] <;> ring
  · simp [flip]; ring

theorem flip_smul (i : Fin n) (m : ℕ) (F : Form n) : flip i (m • F) = m • flip i F := by
  refine Prod.ext (funext fun v => ?_) ?_
  · cases v with
    | inl k => by_cases h : k = i <;> simp [flip, h, mul_add]
    | inr p => by_cases h : mem i p <;> simp [flip, h]
  · simp [flip, mul_add]

theorem flip_dvd (i : Fin n) (g : ℤ) (F : Form n) (hd : ∀ v, g ∣ F.1 v) : ∀ v, g ∣ (flip i F).1 v := by
  intro v
  cases v with
  | inl k =>
    by_cases h : k = i
    · simpa [flip, h] using hd (.inl i)
    · simp [flip, h]; exact dvd_add (hd _) (hd _)
  | inr p =>
    by_cases h : mem i p
    · simpa [flip, h] using hd (.inr p)
    · simp [flip, h]; exact hd _

theorem flip_divF (i : Fin n) (g : ℤ) (F : Form n) (hd : ∀ v, g ∣ F.1 v) :
    flip i (divF g F) = divF g (flip i F) := by
  refine Prod.ext (funext fun v => ?_) ?_
  · cases v with
    | inl k =>
      by_cases h : k = i
      · simp [flip, divF, h, Int.neg_ediv_of_dvd (hd _)]
      · simp [flip, divF, h, Int.add_ediv_of_dvd_left (hd _)]
    | inr p =>
      by_cases h : mem i p
      · simp [flip, divF, h, Int.neg_ediv_of_dvd (hd _)]
      · simp [flip, divF, h]
  · simp [flip, divF, Int.add_ediv_of_dvd_right (hd _)]


/-! ### 監査用の具体例（空虚でないこと・定義の検算） -/

/-- 除算との入れ替わりの仮定を満たす例（g = 2、全ての係数が偶数の式） -/
example : ∀ v, (2 : ℤ) ∣ ((fun _ => 2, 3) : Form 2).1 v := fun _ => ⟨1, by norm_num⟩

end UB2Flip

namespace UB2Ident
open UB1

/-- L_C = Σ σ（σ = 2ℓ − 1） -/
def L (a b c : Bool) : ℤ := s a + s b + s c

/-- **D5**：節ごとの恒等式 2z = L − Q + 6[t = 0]（z_C = (L_C − Q_C)/2 + 3[t_C = 0]）。8 通りの decide -/
theorem id_zLQ : ∀ a b c : Bool, 2 * z a b c = L a b c - Q a b c + 6 * t0 a b c := by decide

/-- 定義の検算：全て真（t = 3）なら L = 3、Q = 3、z = 0 -/
example : L true true true = 3 ∧ Q true true true = 3 ∧ z true true true = 0 := by decide

/-- 定義の検算：ちょうど 2 つ真なら z = 1、L = 1、Q = −1 -/
example : z true true false = 1 ∧ L true true false = 1 ∧ Q true true false = -1 := by decide

end UB2Ident
