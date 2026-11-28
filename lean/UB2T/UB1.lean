/-
著者：avaava791。2026-11-27 17:3x JST、Claude Code（第27版 addendum3 U-A）。
UB1_THEORY_v1 の補題 U2・U4 の部品：
(1) 節ごとの恒等式（3 つのリテラルの値 ℓ ∈ {0,1} の 8 通り）
    t = 1 + z + 2w − [t=0]、Q = 4([t=0]+[t=3]) − 1（σ = 2ℓ − 1、Q = Σ_{i<j} σ_i σ_j）、[t=2] = e₂ − 3e₃
(2) 補題 U2 の整数の部分：S = N + 2R、S ≥ |E|、|E| − N が奇数 ⇒ S ≥ |E| + 1
(3) 補題 U6 の整数の部分：各節で t = 1 + 2w（t 奇数のとき）を組で足すと 2(R − W) = |E| − N、|E| − N が奇数なら矛盾
-/
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Tactic.Ring

namespace UB1

/-- リテラルの値（Bool を 0/1 の整数に） -/
def v (b : Bool) : ℤ := if b then 1 else 0

/-- 真のリテラルの数 -/
def t (a b c : Bool) : ℤ := v a + v b + v c

def ind (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

/-- z_C = [t = 2]、w_C = [t = 3] -/
def z (a b c : Bool) : ℤ := ind (t a b c = 2)
def w (a b c : Bool) : ℤ := ind (t a b c = 3)
def t0 (a b c : Bool) : ℤ := ind (t a b c = 0)

/-- σ = 2ℓ − 1 ∈ {±1} -/
def s (x : Bool) : ℤ := 2 * v x - 1

/-- Q_C = Σ_{i<j} σ_i σ_j -/
def Q (a b c : Bool) : ℤ := s a * s b + s a * s c + s b * s c

/-- 基本対称式 e₂・e₃ -/
def e2 (a b c : Bool) : ℤ := v a * v b + v a * v c + v b * v c
def e3 (a b c : Bool) : ℤ := v a * v b * v c

/-- (1a) t = 1 + z + 2w − [t=0] -/
theorem id_t : ∀ a b c : Bool, t a b c = 1 + z a b c + 2 * w a b c - t0 a b c := by decide

/-- (1b) Q = 4([t=0] + [t=3]) − 1 -/
theorem id_Q : ∀ a b c : Bool, Q a b c = 4 * (t0 a b c + w a b c) - 1 := by decide

/-- (1c) [t=2] = e₂ − 3e₃ -/
theorem id_z : ∀ a b c : Bool, z a b c = e2 a b c - 3 * e3 a b c := by decide

/-- (1d) w = e₃ -/
theorem id_w : ∀ a b c : Bool, w a b c = e3 a b c := by decide

/-- (1e) 節を満たす（t ≥ 1）なら t = 1 + z + 2w -/
theorem id_t_sat : ∀ a b c : Bool, 1 ≤ t a b c → t a b c = 1 + z a b c + 2 * w a b c := by decide

/-- (2) 補題 U2 の整数の部分 -/
theorem U2_int (S E N R : ℤ) (hS : S = N + 2 * R) (hge : E ≤ S) (hodd : Odd (E - N)) :
    E + 1 ≤ S := by
  obtain ⟨k, hk⟩ := hodd
  omega

/-- (2′) CP の形：2R ≥ E − N で E − N が奇数なら、2 で割って切り上げて R ≥ (E − N + 1)/2 -/
theorem U2_round (R E N : ℤ) (h : E - N ≤ 2 * R) (hodd : Odd (E - N)) : E - N + 1 ≤ 2 * R := by
  obtain ⟨k, hk⟩ := hodd
  omega

/-- (3) 補題 U6 の整数の部分：Σ t = N + 2R、各節で t = 1 + 2w なら Σ t = E + 2W、よって 2(R − W) = E − N。奇数なら矛盾 -/
theorem U6_int (St E N R W : ℤ) (h1 : St = N + 2 * R) (h2 : St = E + 2 * W) (hodd : Odd (E - N)) :
    False := by
  obtain ⟨k, hk⟩ := hodd
  omega

/-- 仮定が空でないことの例：U2_int の仮定を満たす数（S = 3、E = 2、N = 1、R = 1）。結論 3 ≤ 3 -/
example : (2 : ℤ) + 1 ≤ 3 := U2_int 3 2 1 1 (by norm_num) (by norm_num) ⟨0, by norm_num⟩

end UB1
