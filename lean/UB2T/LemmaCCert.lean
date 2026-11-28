/-
著者：avaava791。2026-11-27 20:09 JST、Claude Code（Opus 5.5）、第28版 N2。
CP の導出の証明書（行の列）の点検器と、その正しさ。
各行は疎な係数の表（変数, 係数）と定数。根拠は 3 種類：
  ax a（公理 a と同じ式）、comb [(m, j), …]（前の行 j の非負の整数倍 m の和、空でない）、
  div j g（前の行 j の全ての変数の係数が g > 0 で割り切れ、係数を g で割り、定数は切り捨て）。
点検器 checkAll は Bool を返し、具体例では decide（カーネルの簡約）で評価する。native_decide は使わない。
-/
import UB2T.LemmaCS

namespace LemmaC

variable {n : ℕ}

/-! ### 全ての変数の表 -/

/-- 全ての対 (i, j)、i < j -/
def allPairs (n : ℕ) : List (Pair n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).filterMap fun j =>
    if h : i < j then some ⟨(i, j), h⟩ else none

/-- 全ての変数 -/
def allVars (n : ℕ) : List (Var n) :=
  (List.finRange n).map Sum.inl ++ (allPairs n).map Sum.inr

theorem mem_allVars (v : Var n) : v ∈ allVars n := by
  cases v with
  | inl i => simp [allVars, List.mem_finRange]
  | inr p =>
    simp only [allVars, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
      Sum.inr.injEq, exists_eq_right, false_or]
    simp only [allPairs, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
    exact ⟨p.1.1, p.1.2, by simp [p.2]⟩

/-! ### 具体的な行 -/

/-- 具体的な行：疎な係数の表と定数 -/
abbrev Line (n : ℕ) := List (Var n × ℤ) × ℤ

/-- 表の中の v の係数（重複があれば足す） -/
def coeff : List (Var n × ℤ) → Var n → ℤ
  | [], _ => 0
  | (w, c) :: l, v => (if w = v then c else 0) + coeff l v

def toForm (L : Line n) : Form n := (coeff L.1, L.2)

/-- 具体的な行が式 F と等しいか（全ての変数で係数を比べる） -/
def lineEq (L : Line n) (F : Form n) : Bool :=
  (allVars n).all (fun v => coeff L.1 v == F.1 v) && L.2 == F.2

theorem toForm_of_lineEq {L : Line n} {F : Form n} (h : lineEq L F = true) : toForm L = F := by
  simp only [lineEq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact Prod.ext (funext fun v => h.1 v (mem_allVars v)) h.2

/-! ### 根拠と点検器 -/

inductive Just (n : ℕ) where
  | ax (a : Ax n)
  | comb (l : List (ℕ × ℕ))
  | div (j : ℕ) (g : ℕ)

def zeroLine : Line n := ([], 0)

/-- comb の係数・定数 -/
def combC (prev : List (Line n)) : List (ℕ × ℕ) → Var n → ℤ
  | [], _ => 0
  | (m, j) :: l, v => (m : ℤ) * coeff (prev.getD j zeroLine).1 v + combC prev l v

def combK (prev : List (Line n)) : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (m, j) :: l => (m : ℤ) * (prev.getD j zeroLine).2 + combK prev l

/-- 1 行の点検 -/
def checkStep (prev : List (Line n)) (L : Line n) : Just n → Bool
  | .ax a => lineEq L (axF a)
  | .comb l => !l.isEmpty && l.all (fun p => decide (p.2 < prev.length)) &&
      (allVars n).all (fun v => coeff L.1 v == combC prev l v) && L.2 == combK prev l
  | .div j g => decide (j < prev.length) && decide (0 < g) &&
      (allVars n).all (fun v => coeff (prev.getD j zeroLine).1 v % (g : ℤ) == 0 &&
        coeff L.1 v == coeff (prev.getD j zeroLine).1 v / (g : ℤ)) &&
      L.2 == (prev.getD j zeroLine).2 / (g : ℤ)

/-- 証明書全体の点検（prev はそれまでの行、番号は 0 から通し） -/
def checkAll : List (Line n) → List (Line n × Just n) → Bool
  | _, [] => true
  | prev, (L, j) :: rest => checkStep prev L j && checkAll (prev ++ [L]) rest

/-! ### 点検器の正しさ -/

/-- comb の行の式 -/
def combForm (prev : List (Line n)) : List (ℕ × ℕ) → Form n
  | [] => 0
  | (m, j) :: l => m • toForm (prev.getD j zeroLine) + combForm prev l

theorem combForm_fst (prev : List (Line n)) (l : List (ℕ × ℕ)) (v : Var n) :
    (combForm prev l).1 v = combC prev l v := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨m, j⟩ := p
    simp [combForm, combC, ih, toForm]

theorem combForm_snd (prev : List (Line n)) (l : List (ℕ × ℕ)) :
    (combForm prev l).2 = combK prev l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨m, j⟩ := p
    simp [combForm, combK, ih, toForm]

theorem derivable_getD {prev : List (Line n)} (hprev : ∀ M ∈ prev, Derivable (toForm M))
    {j : ℕ} (hj : j < prev.length) : Derivable (toForm (prev.getD j zeroLine)) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact hprev _ (List.getElem_mem hj)

theorem derivable_combForm {prev : List (Line n)} (hprev : ∀ M ∈ prev, Derivable (toForm M)) :
    ∀ l : List (ℕ × ℕ), l ≠ [] → (∀ p ∈ l, p.2 < prev.length) → Derivable (combForm prev l)
  | [], h, _ => absurd rfl h
  | [(m, j)], _, hl => by
    have := Derivable.smul m (derivable_getD hprev (hl (m, j) (by simp)))
    simpa [combForm] using this
  | (m, j) :: q :: l, _, hl => by
    have h1 := Derivable.smul m (derivable_getD hprev (hl (m, j) (by simp)))
    have h2 := derivable_combForm hprev (q :: l) (by simp)
      (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    exact Derivable.add h1 h2

theorem checkStep_sound {prev : List (Line n)} {L : Line n} {J : Just n}
    (h : checkStep prev L J = true) (hprev : ∀ M ∈ prev, Derivable (toForm M)) :
    Derivable (toForm L) := by
  cases J with
  | ax a =>
    simp only [checkStep] at h
    rw [toForm_of_lineEq h]; exact Derivable.ax a
  | comb l =>
    simp only [checkStep, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hne, hidx⟩, hc⟩, hk⟩ := h
    have : toForm L = combForm prev l :=
      Prod.ext (funext fun v => by rw [combForm_fst]; exact hc v (mem_allVars v))
        (by rw [combForm_snd]; exact hk)
    rw [this]
    exact derivable_combForm hprev l hne hidx
  | div j g =>
    simp only [checkStep, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    obtain ⟨⟨⟨hj, hg⟩, hc⟩, hk⟩ := h
    have hM := derivable_getD hprev hj
    have hg' : (0 : ℤ) < g := by exact_mod_cast hg
    have hd : ∀ v, (g : ℤ) ∣ (toForm (prev.getD j zeroLine)).1 v :=
      fun v => Int.dvd_of_emod_eq_zero (hc v (mem_allVars v)).1
    have : toForm L = divF g (toForm (prev.getD j zeroLine)) :=
      Prod.ext (funext fun v => (hc v (mem_allVars v)).2) hk
    rw [this]
    exact Derivable.div g hg' hd hM

theorem checkAll_sound : ∀ (cert : List (Line n × Just n)) (prev : List (Line n)),
    checkAll prev cert = true → (∀ M ∈ prev, Derivable (toForm M)) →
    ∀ M ∈ prev ++ cert.map Prod.fst, Derivable (toForm M)
  | [], prev, _, hprev => by simpa using hprev
  | (L, J) :: rest, prev, h, hprev => by
    simp only [checkAll, Bool.and_eq_true] at h
    have hL := checkStep_sound h.1 hprev
    have hprev' : ∀ M ∈ prev ++ [L], Derivable (toForm M) := by
      intro M hM
      rcases List.mem_append.1 hM with hM | hM
      · exact hprev M hM
      · rw [List.mem_singleton.1 hM]; exact hL
    have := checkAll_sound rest (prev ++ [L]) h.2 hprev'
    intro M hM
    apply this
    simpa using hM

/-- 証明書の k 番目の行が F に等しいか -/
def lineAt (cert : List (Line n × Just n)) (k : ℕ) (F : Form n) : Bool :=
  decide (k < cert.length) && lineEq (cert.getD k (zeroLine, .comb [])).1 F

/-- 証明書が通り、その k 番目の行が F に等しければ F は導出可能 -/
theorem derivable_of_check (cert : List (Line n × Just n)) (hc : checkAll [] cert = true)
    (k : ℕ) (F : Form n) (h : lineAt cert k F = true) : Derivable F := by
  simp only [lineAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hk, hF⟩ := h
  have hall := checkAll_sound cert [] hc (by simp)
  rw [← toForm_of_lineEq hF]
  apply hall
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  simp only [List.nil_append]
  exact List.mem_map_of_mem (List.getElem_mem hk)

/-- 点検と行の照合をまとめた Bool -/
def certOK (cert : List (Line n × Just n)) (k : ℕ) (F : Form n) : Bool :=
  checkAll [] cert && lineAt cert k F

theorem derivable_of_certOK (cert : List (Line n × Just n)) (k : ℕ) (F : Form n)
    (h : certOK cert k F = true) : Derivable F := by
  simp only [certOK, Bool.and_eq_true] at h
  exact derivable_of_check cert h.1 k F h.2

end LemmaC
