import Dodecagonal.BetweenPts

/-! # Conditions (C2) and (C3) for the one-dimensional certificate -/

namespace Dodecagonal.Between
open Real

/-- Values of `|k + l|²` for `k, l` short in one star, `k + l ≠ 0`. -/
def TSS (t : ℝ) : Prop := t = 2 - √3 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 2 + √3 ∨ t = 4
/-- Values of `|k + l|²` for `k, l` long in one star, `k + l ≠ 0`. -/
def TLL (t : ℝ) : Prop :=
  t = 1 ∨ t = 2 + √3 ∨ t = 4 + 2 * √3 ∨ t = 6 + 3 * √3 ∨ t = 7 + 4 * √3 ∨ t = 8 + 4 * √3
/-- Values of `|k + l|²` for `k` short and `l` long in one star. -/
def TSL (t : ℝ) : Prop :=
  t = 1 ∨ t = 2 ∨ t = 2 + √3 ∨ t = 4 + √3 ∨ t = 4 + 2 * √3 ∨ t = 5 + 2 * √3

open Classical in
/-- `mask P f` vanishes where `P` holds. -/
noncomputable def mask (P : ℝ → Prop) (f : ℝ → ℝ) (t : ℝ) : ℝ := if P t then 0 else f t

lemma mask_pos {P : ℝ → Prop} {f : ℝ → ℝ} {t : ℝ} (h : P t) : mask P f t = 0 := if_pos h
lemma mask_neg {P : ℝ → Prop} {f : ℝ → ℝ} {t : ℝ} (h : ¬ P t) : mask P f t = f t := if_neg h

noncomputable def mA : ℝ → ℝ := mask (fun t => TSS t ∨ TSL t) fA
noncomputable def mB : ℝ → ℝ := mask (fun t => TLL t ∨ TSL t) fB
noncomputable def mC : ℝ → ℝ := mask (fun t => TSS t ∨ TLL t) fC
noncomputable def mD : ℝ → ℝ := mask TSL fD

lemma s3sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma corr_antisymm {T : Fin 43 → ℝ} {R : ℝ} (σ : Fin 43 → Fin 43)
    (h1 : ∀ i, T i ≠ 0 → pt (σ i) = R - pt i) (h2 : ∀ i, T i ≠ 0 → T (σ i) = - T i) (t : ℝ) :
    corr T t + corr T (R - t) = 0 := by
  by_cases h : ∃ i, T i ≠ 0 ∧ t = pt i
  · obtain ⟨i, hi, rfl⟩ := h
    rw [← h1 i hi, corr_pt, corr_pt, h2 i hi]; ring
  · push Not at h
    by_cases h' : ∃ i, T i ≠ 0 ∧ R - t = pt i
    · obtain ⟨j, hj, e⟩ := h'
      exact absurd (by rw [h1 j hj, ← e]; ring) (h (σ j) (by rw [h2 j hj]; exact neg_ne_zero.2 hj))
    · push Not at h'
      rw [corr_zero h, corr_zero h', add_zero]

def σS : Fin 43 → Fin 43 := ![0, 1, 2, 3, 23, 5, 6, 7, 8, 22, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 13, 21, 9, 4, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]
lemma σS_1 (i : Fin 43) (hi : tS i ≠ 0) : pt (σS i) = 4 - pt i := by
  fin_cases i
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 23 = 4 - pt 4
    show 4 - ((2 + √3 - rA) / 2) = 4 - ((2 + √3 - rA) / 2); ring
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 22 = 4 - pt 9
    show (2 + √3 + rA) / 2 = 4 - (4 - ((2 + √3 + rA) / 2)); ring
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 20 = 4 - pt 13
    show 6 + 2 * √3 - (1 + √3) / 2 - (2 * (1 + √3)) = 4 - ((1 + √3) / 2); ring
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 13 = 4 - pt 20
    show (1 + √3) / 2 = 4 - (6 + 2 * √3 - (1 + √3) / 2 - (2 * (1 + √3))); ring
  · exact absurd rfl hi
  · show pt 9 = 4 - pt 22
    show 4 - ((2 + √3 + rA) / 2) = 4 - ((2 + √3 + rA) / 2); ring
  · show pt 4 = 4 - pt 23
    show (2 + √3 - rA) / 2 = 4 - (4 - ((2 + √3 - rA) / 2)); ring
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
lemma σS_2 (i : Fin 43) (hi : tS i ≠ 0) : tS (σS i) = - tS i := by
  fin_cases i
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tS 23 = - tS 4
    show (-143/2500 : ℝ) = - (143/2500 : ℝ); norm_num
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tS 22 = - tS 9
    show (883/5000 : ℝ) = - (-883/5000 : ℝ); norm_num
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tS 20 = - tS 13
    show (-1923/10000 : ℝ) = - (1923/10000 : ℝ); norm_num
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tS 13 = - tS 20
    show (1923/10000 : ℝ) = - (-1923/10000 : ℝ); norm_num
  · exact absurd rfl hi
  · show tS 9 = - tS 22
    show (-883/5000 : ℝ) = - (883/5000 : ℝ); norm_num
  · show tS 4 = - tS 23
    show (143/2500 : ℝ) = - (-143/2500 : ℝ); norm_num
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
/-- **Condition (C2)**. -/
lemma gS_add (t : ℝ) : gS t + gS (4 - t) = 43 / 20 := by
  have h := corr_antisymm σS σS_1 σS_2 t
  simp only [gS, genS]; linarith

def σL : Fin 43 → Fin 43 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 42, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 41, 30, 38, 32, 33, 34, 35, 36, 37, 31, 39, 40, 29, 16]
lemma σL_1 (i : Fin 43) (hi : tL i ≠ 0) : pt (σL i) = 4 * (2 + √3) - pt i := by
  fin_cases i
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 42 = 4 * (2 + √3) - pt 16
    show 4 * (2 + √3) - ((5 + 3 * √3 - rB1) / 2) = 4 * (2 + √3) - ((5 + 3 * √3 - rB1) / 2); ring
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 41 = 4 * (2 + √3) - pt 29
    show 4 * (2 + √3) - ((3 + 2 * √3 + rB3) / 2) = 4 * (2 + √3) - ((3 + 2 * √3 + rB3) / 2); ring
  · exact absurd rfl hi
  · show pt 38 = 4 * (2 + √3) - pt 31
    show (5 + 3 * √3 + rB1) / 2 = 4 * (2 + √3) - (4 * (2 + √3) - ((5 + 3 * √3 + rB1) / 2)); ring
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 31 = 4 * (2 + √3) - pt 38
    show 4 * (2 + √3) - ((5 + 3 * √3 + rB1) / 2) = 4 * (2 + √3) - ((5 + 3 * √3 + rB1) / 2); ring
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 29 = 4 * (2 + √3) - pt 41
    show (3 + 2 * √3 + rB3) / 2 = 4 * (2 + √3) - (4 * (2 + √3) - ((3 + 2 * √3 + rB3) / 2)); ring
  · show pt 16 = 4 * (2 + √3) - pt 42
    show (5 + 3 * √3 - rB1) / 2 = 4 * (2 + √3) - (4 * (2 + √3) - ((5 + 3 * √3 - rB1) / 2)); ring
lemma σL_2 (i : Fin 43) (hi : tL i ≠ 0) : tL (σL i) = - tL i := by
  fin_cases i
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tL 42 = - tL 16
    show (-146/625 : ℝ) = - (146/625 : ℝ); norm_num
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tL 41 = - tL 29
    show (-8039/10000 : ℝ) = - (8039/10000 : ℝ); norm_num
  · exact absurd rfl hi
  · show tL 38 = - tL 31
    show (361/500 : ℝ) = - (-361/500 : ℝ); norm_num
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tL 31 = - tL 38
    show (-361/500 : ℝ) = - (361/500 : ℝ); norm_num
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tL 29 = - tL 41
    show (8039/10000 : ℝ) = - (-8039/10000 : ℝ); norm_num
  · show tL 16 = - tL 42
    show (146/625 : ℝ) = - (-146/625 : ℝ); norm_num
/-- **Condition (C2)**. -/
lemma gL_add (t : ℝ) : gL t + gL (4 * (2 + √3) - t) = 43 / 20 := by
  have h := corr_antisymm σL σL_1 σL_2 t
  simp only [gL, genL]; linarith

def σM : Fin 43 → Fin 43 := ![0, 1, 2, 3, 40, 5, 6, 38, 37, 9, 36, 35, 12, 13, 14, 15, 34, 17, 18, 19, 20, 33, 32, 23, 30, 25, 27, 26, 28, 29, 24, 31, 22, 21, 16, 11, 10, 8, 7, 39, 4, 41, 42]
lemma σM_1 (i : Fin 43) (hi : tM i ≠ 0) : pt (σM i) = 2 * (3 + √3) - pt i := by
  fin_cases i
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 40 = 2 * (3 + √3) - pt 4
    show 2 * (3 + √3) - ((2 + √3 - rA) / 2) = 2 * (3 + √3) - ((2 + √3 - rA) / 2); ring
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 38 = 2 * (3 + √3) - pt 7
    show (5 + 3 * √3 + rB1) / 2 = 2 * (3 + √3) - (2 * (3 + √3) - ((5 + 3 * √3 + rB1) / 2)); ring
  · show pt 37 = 2 * (3 + √3) - pt 8
    show 2 * (3 + √3) - ((4 + 3 * √3 - rD1) / 2) = 2 * (3 + √3) - ((4 + 3 * √3 - rD1) / 2); ring
  · exact absurd rfl hi
  · show pt 36 = 2 * (3 + √3) - pt 10
    show (4 + 3 * √3 + rD1) / 2 = 2 * (3 + √3) - (2 * (3 + √3) - ((4 + 3 * √3 + rD1) / 2)); ring
  · show pt 35 = 2 * (3 + √3) - pt 11
    show 2 * (3 + √3) - ((4 + 2 * √3 - rD3) / 2) = 2 * (3 + √3) - ((4 + 2 * √3 - rD3) / 2); ring
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 34 = 2 * (3 + √3) - pt 16
    show 2 * (3 + √3) - ((5 + 3 * √3 - rB1) / 2) = 2 * (3 + √3) - ((5 + 3 * √3 - rB1) / 2); ring
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 33 = 2 * (3 + √3) - pt 21
    show 2 * (3 + √3) - (1 + √3) = 2 * (3 + √3) - (1 + √3); ring
  · show pt 32 = 2 * (3 + √3) - pt 22
    show 2 * (3 + √3) - ((2 + √3 + rA) / 2) = 2 * (3 + √3) - ((2 + √3 + rA) / 2); ring
  · exact absurd rfl hi
  · show pt 30 = 2 * (3 + √3) - pt 24
    show (4 + 2 * √3 + rD3) / 2 = 2 * (3 + √3) - (2 * (3 + √3) - ((4 + 2 * √3 + rD3) / 2)); ring
  · exact absurd rfl hi
  · show pt 27 = 2 * (3 + √3) - pt 26
    show (3 + 2 * √3 + rD5) / 2 = 2 * (3 + √3) - (2 * (3 + √3) - ((3 + 2 * √3 + rD5) / 2)); ring
  · show pt 26 = 2 * (3 + √3) - pt 27
    show 2 * (3 + √3) - ((3 + 2 * √3 + rD5) / 2) = 2 * (3 + √3) - ((3 + 2 * √3 + rD5) / 2); ring
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show pt 24 = 2 * (3 + √3) - pt 30
    show 2 * (3 + √3) - ((4 + 2 * √3 + rD3) / 2) = 2 * (3 + √3) - ((4 + 2 * √3 + rD3) / 2); ring
  · exact absurd rfl hi
  · show pt 22 = 2 * (3 + √3) - pt 32
    show (2 + √3 + rA) / 2 = 2 * (3 + √3) - (2 * (3 + √3) - ((2 + √3 + rA) / 2)); ring
  · show pt 21 = 2 * (3 + √3) - pt 33
    show 1 + √3 = 2 * (3 + √3) - (2 * (3 + √3) - (1 + √3)); ring
  · show pt 16 = 2 * (3 + √3) - pt 34
    show (5 + 3 * √3 - rB1) / 2 = 2 * (3 + √3) - (2 * (3 + √3) - ((5 + 3 * √3 - rB1) / 2)); ring
  · show pt 11 = 2 * (3 + √3) - pt 35
    show (4 + 2 * √3 - rD3) / 2 = 2 * (3 + √3) - (2 * (3 + √3) - ((4 + 2 * √3 - rD3) / 2)); ring
  · show pt 10 = 2 * (3 + √3) - pt 36
    show 2 * (3 + √3) - ((4 + 3 * √3 + rD1) / 2) = 2 * (3 + √3) - ((4 + 3 * √3 + rD1) / 2); ring
  · show pt 8 = 2 * (3 + √3) - pt 37
    show (4 + 3 * √3 - rD1) / 2 = 2 * (3 + √3) - (2 * (3 + √3) - ((4 + 3 * √3 - rD1) / 2)); ring
  · show pt 7 = 2 * (3 + √3) - pt 38
    show 2 * (3 + √3) - ((5 + 3 * √3 + rB1) / 2) = 2 * (3 + √3) - ((5 + 3 * √3 + rB1) / 2); ring
  · exact absurd rfl hi
  · show pt 4 = 2 * (3 + √3) - pt 40
    show (2 + √3 - rA) / 2 = 2 * (3 + √3) - (2 * (3 + √3) - ((2 + √3 - rA) / 2)); ring
  · exact absurd rfl hi
  · exact absurd rfl hi
lemma σM_2 (i : Fin 43) (hi : tM i ≠ 0) : tM (σM i) = - tM i := by
  fin_cases i
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tM 40 = - tM 4
    show (-173/500 : ℝ) = - (173/500 : ℝ); norm_num
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tM 38 = - tM 7
    show (91/200 : ℝ) = - (-91/200 : ℝ); norm_num
  · show tM 37 = - tM 8
    show (-1769/5000 : ℝ) = - (1769/5000 : ℝ); norm_num
  · exact absurd rfl hi
  · show tM 36 = - tM 10
    show (903/2000 : ℝ) = - (-903/2000 : ℝ); norm_num
  · show tM 35 = - tM 11
    show (-507/2000 : ℝ) = - (507/2000 : ℝ); norm_num
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tM 34 = - tM 16
    show (-227/625 : ℝ) = - (227/625 : ℝ); norm_num
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tM 33 = - tM 21
    show (-1911/10000 : ℝ) = - (1911/10000 : ℝ); norm_num
  · show tM 32 = - tM 22
    show (-1897/5000 : ℝ) = - (1897/5000 : ℝ); norm_num
  · exact absurd rfl hi
  · show tM 30 = - tM 24
    show (1733/5000 : ℝ) = - (-1733/5000 : ℝ); norm_num
  · exact absurd rfl hi
  · show tM 27 = - tM 26
    show (3681/10000 : ℝ) = - (-3681/10000 : ℝ); norm_num
  · show tM 26 = - tM 27
    show (-3681/10000 : ℝ) = - (3681/10000 : ℝ); norm_num
  · exact absurd rfl hi
  · exact absurd rfl hi
  · show tM 24 = - tM 30
    show (-1733/5000 : ℝ) = - (1733/5000 : ℝ); norm_num
  · exact absurd rfl hi
  · show tM 22 = - tM 32
    show (1897/5000 : ℝ) = - (-1897/5000 : ℝ); norm_num
  · show tM 21 = - tM 33
    show (1911/10000 : ℝ) = - (-1911/10000 : ℝ); norm_num
  · show tM 16 = - tM 34
    show (227/625 : ℝ) = - (-227/625 : ℝ); norm_num
  · show tM 11 = - tM 35
    show (507/2000 : ℝ) = - (-507/2000 : ℝ); norm_num
  · show tM 10 = - tM 36
    show (-903/2000 : ℝ) = - (903/2000 : ℝ); norm_num
  · show tM 8 = - tM 37
    show (1769/5000 : ℝ) = - (-1769/5000 : ℝ); norm_num
  · show tM 7 = - tM 38
    show (-91/200 : ℝ) = - (91/200 : ℝ); norm_num
  · exact absurd rfl hi
  · show tM 4 = - tM 40
    show (173/500 : ℝ) = - (-173/500 : ℝ); norm_num
  · exact absurd rfl hi
  · exact absurd rfl hi
/-- **Condition (C2)**. -/
lemma gM_add (t : ℝ) : gM t + gM (2 * (3 + √3) - t) = 43 / 20 := by
  have h := corr_antisymm σM σM_1 σM_2 t
  simp only [gM, genM]; linarith

lemma tri {t1 t2 t3 u2 u3 s p : ℝ} (h1 : t1 ≠ 0) (hs : t1 + t2 + t3 = s) (hp : t1 * t2 * t3 = p)
    (us : t1 + u2 + u3 = s) (up : t1 * u2 * u3 = p) : (t2 = u2 ∧ t3 = u3) ∨ (t2 = u3 ∧ t3 = u2) := by
  have h2 : t1 * ((t2 - u2) * (t2 - u3)) = 0 := by
    linear_combination t1 * t2 * hs - hp - t1 * t2 * us + up
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h1) with h | h
  · left; exact ⟨by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith⟩

lemma mA_22 : mA (pt 22) = genA (pt 22) + ((219/500 : ℝ)) := by
  have h : ¬ (fun t => TSS t ∨ TSL t) (pt 22) := by
    have := pt_22; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mA, mask_neg h, fA, corr_pt]; rfl

lemma mA_4 : mA (pt 4) = genA (pt 4) + (genA (3) - (219/500 : ℝ)) := by
  have h : ¬ (fun t => TSS t ∨ TSL t) (pt 4) := by
    have := pt_4; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mA, mask_neg h, fA, corr_pt]; rfl

lemma trA_t_22_4_s : (3) + pt 22 + pt 4 = 5 + √3 := by
  show (3) + (2 + √3 + rA) / 2 + ((2 + √3 - rA) / 2) = 5 + √3; ring
lemma trA_t_22_4_p : (3) * pt 22 * pt 4 = 4 + 2 * √3 := by
  show (3) * ((2 + √3 + rA) / 2) * ((2 + √3 - rA) / 2) = 4 + 2 * √3
  linear_combination (-3/4) * rA_sq + (3/4) * s3sq
lemma trA_t_22_4_v : mA (3) + mA (pt 22) + mA (pt 4) = 3 := by
  have h0 : mA (3) = 0 := mask_pos (Or.inl (by simp [TSS]))
  have e := trA_t_22_4_s
  rw [h0, mA_22, mA_4]
  simp only [genA]; linarith

lemma mA_13 : mA (pt 13) = genA (pt 13) + (genA (4) / 2) := by
  have h : ¬ (fun t => TSS t ∨ TSL t) (pt 13) := by
    have := pt_13; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mA, mask_neg h, fA, corr_pt]; rfl

lemma trA_t_13_13_s : (4) + pt 13 + pt 13 = 5 + √3 := by
  show (4) + (1 + √3) / 2 + ((1 + √3) / 2) = 5 + √3; ring
lemma trA_t_13_13_p : (4) * pt 13 * pt 13 = 4 + 2 * √3 := by
  show (4) * ((1 + √3) / 2) * ((1 + √3) / 2) = 4 + 2 * √3
  linear_combination (1) * s3sq
lemma trA_t_13_13_v : mA (4) + mA (pt 13) + mA (pt 13) = 3 := by
  have h0 : mA (4) = 0 := mask_pos (Or.inl (by simp [TSS]))
  have e := trA_t_13_13_s
  rw [h0, mA_13]
  simp only [genA]; linarith

lemma mB_38 : mB (pt 38) = genB (pt 38) + ((5271/5000 : ℝ)) := by
  have h : ¬ (fun t => TLL t ∨ TSL t) (pt 38) := by
    have := pt_38; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mB, mask_neg h, fB, corr_pt]; rfl

lemma mB_16 : mB (pt 16) = genB (pt 16) + (genB (2) - (5271/5000 : ℝ)) := by
  have h : ¬ (fun t => TLL t ∨ TSL t) (pt 16) := by
    have := pt_16; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mB, mask_neg h, fB, corr_pt]; rfl

lemma trB_t_38_16_s : (2) + pt 38 + pt 16 = 7 + 3 * √3 := by
  show (2) + (5 + 3 * √3 + rB1) / 2 + ((5 + 3 * √3 - rB1) / 2) = 7 + 3 * √3; ring
lemma trB_t_38_16_p : (2) * pt 38 * pt 16 = 14 + 8 * √3 := by
  show (2) * ((5 + 3 * √3 + rB1) / 2) * ((5 + 3 * √3 - rB1) / 2) = 14 + 8 * √3
  linear_combination (-1/2) * rB1_sq + (9/2) * s3sq
lemma trB_t_38_16_v : mB (2) + mB (pt 38) + mB (pt 16) = 3 := by
  have h0 : mB (2) = 0 := mask_pos (Or.inr (by simp [TSL]))
  have e := trB_t_38_16_s
  rw [h0, mB_38, mB_16]
  simp only [genB]; linarith

lemma mB_29 : mB (pt 29) = genB (pt 29) + ((2719/5000 : ℝ)) := by
  have h : ¬ (fun t => TLL t ∨ TSL t) (pt 29) := by
    have := pt_29; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mB, mask_neg h, fB, corr_pt]; rfl

lemma mB_3 : mB (pt 3) = genB (pt 3) + (genB (4 + √3) - (2719/5000 : ℝ)) := by
  have h : ¬ (fun t => TLL t ∨ TSL t) (pt 3) := by
    have := pt_3; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mB, mask_neg h, fB, corr_pt]; rfl

lemma trB_t_29_3_s : (4 + √3) + pt 29 + pt 3 = 7 + 3 * √3 := by
  show (4 + √3) + (3 + 2 * √3 + rB3) / 2 + ((3 + 2 * √3 - rB3) / 2) = 7 + 3 * √3; ring
lemma trB_t_29_3_p : (4 + √3) * pt 29 * pt 3 = 14 + 8 * √3 := by
  show (4 + √3) * ((3 + 2 * √3 + rB3) / 2) * ((3 + 2 * √3 - rB3) / 2) = 14 + 8 * √3
  linear_combination (-√3/4 - 1) * rB3_sq + (√3 + 70/13) * s3sq
lemma trB_t_29_3_v : mB (4 + √3) + mB (pt 29) + mB (pt 3) = 3 := by
  have h0 : mB (4 + √3) = 0 := mask_pos (Or.inr (by simp [TSL]))
  have e := trB_t_29_3_s
  rw [h0, mB_29, mB_3]
  simp only [genB]; linarith

lemma mB_17 : mB (pt 17) = genB (pt 17) + ((151/2000 : ℝ)) := by
  have h : ¬ (fun t => TLL t ∨ TSL t) (pt 17) := by
    have := pt_17; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mB, mask_neg h, fB, corr_pt]; rfl

lemma mB_14 : mB (pt 14) = genB (pt 14) + (genB (5 + 2 * √3) - (151/2000 : ℝ)) := by
  have h : ¬ (fun t => TLL t ∨ TSL t) (pt 14) := by
    have := pt_14; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mB, mask_neg h, fB, corr_pt]; rfl

lemma trB_t_17_14_s : (5 + 2 * √3) + pt 17 + pt 14 = 7 + 3 * √3 := by
  show (5 + 2 * √3) + (2 + √3 + rB5) / 2 + ((2 + √3 - rB5) / 2) = 7 + 3 * √3; ring
lemma trB_t_17_14_p : (5 + 2 * √3) * pt 17 * pt 14 = 14 + 8 * √3 := by
  show (5 + 2 * √3) * ((2 + √3 + rB5) / 2) * ((2 + √3 - rB5) / 2) = 14 + 8 * √3
  linear_combination (-√3/2 - 5/4) * rB5_sq + (√3/2 + 161/52) * s3sq
lemma trB_t_17_14_v : mB (5 + 2 * √3) + mB (pt 17) + mB (pt 14) = 3 := by
  have h0 : mB (5 + 2 * √3) = 0 := mask_pos (Or.inr (by simp [TSL]))
  have e := trB_t_17_14_s
  rw [h0, mB_17, mB_14]
  simp only [genB]; linarith

lemma mD_36 : mD (pt 36) = genD (pt 36) + ((1011/1250 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 36) := by
    have := pt_36; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma mD_8 : mD (pt 8) = genD (pt 8) + (genC (2 - √3) - (1011/1250 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 8) := by
    have := pt_8; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma cd_t_36_8a_s : (2 - √3) + (pt 36) + (pt 8) = 6 + 2 * √3 := by
  show (2 - √3) + ((4 + 3 * √3 + rD1) / 2) + ((4 + 3 * √3 - rD1) / 2) = 6 + 2 * √3; ring
lemma cd_t_36_8a_p : (pt 36) * (pt 8) = 4 + 2 * √3 := by
  show ((4 + 3 * √3 + rD1) / 2) * ((4 + 3 * √3 - rD1) / 2) = 4 + 2 * √3
  linear_combination (-1/4) * rD1_sq + (9/4) * s3sq
lemma cd_t_36_8a_v : mC (2 - √3) + mD (pt 36) + mD (pt 8) = 3 := by
  have h0 : mC (2 - √3) = 0 := mask_pos (Or.inl (by simp [TSS]))
  have e := cd_t_36_8a_s
  rw [h0, mD_36, mD_8]
  simp only [genC, genD]; linarith

lemma mD_30 : mD (pt 30) = genD (pt 30) + ((3371/5000 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 30) := by
    have := pt_30; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma mD_11 : mD (pt 11) = genD (pt 11) + (genC (2) - (3371/5000 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 11) := by
    have := pt_11; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma cd_t_30_11b_s : (2) + (pt 30) + (pt 11) = 6 + 2 * √3 := by
  show (2) + ((4 + 2 * √3 + rD3) / 2) + ((4 + 2 * √3 - rD3) / 2) = 6 + 2 * √3; ring
lemma cd_t_30_11b_p : (pt 30) * (pt 11) = 4 + 2 * √3 := by
  show ((4 + 2 * √3 + rD3) / 2) * ((4 + 2 * √3 - rD3) / 2) = 4 + 2 * √3
  linear_combination (-1/4) * rD3_sq + (1) * s3sq
lemma cd_t_30_11b_v : mC (2) + mD (pt 30) + mD (pt 11) = 3 := by
  have h0 : mC (2) = 0 := mask_pos (Or.inl (by simp [TSS]))
  have e := cd_t_30_11b_s
  rw [h0, mD_30, mD_11]
  simp only [genC, genD]; linarith

lemma mD_27 : mD (pt 27) = genD (pt 27) + ((7361/10000 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 27) := by
    have := pt_27; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma mD_15 : mD (pt 15) = genD (pt 15) + (genC (3) - (7361/10000 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 15) := by
    have := pt_15; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma cd_t_27_15c_s : (3) + (pt 27) + (pt 15) = 6 + 2 * √3 := by
  show (3) + ((3 + 2 * √3 + rD5) / 2) + ((3 + 2 * √3 - rD5) / 2) = 6 + 2 * √3; ring
lemma cd_t_27_15c_p : (pt 27) * (pt 15) = 4 + 2 * √3 := by
  show ((3 + 2 * √3 + rD5) / 2) * ((3 + 2 * √3 - rD5) / 2) = 4 + 2 * √3
  linear_combination (-1/4) * rD5_sq + (1) * s3sq
lemma cd_t_27_15c_v : mC (3) + mD (pt 27) + mD (pt 15) = 3 := by
  have h0 : mC (3) = 0 := mask_pos (Or.inl (by simp [TSS]))
  have e := cd_t_27_15c_s
  rw [h0, mD_27, mD_15]
  simp only [genC, genD]; linarith

lemma mD_21 : mD (pt 21) = genD (pt 21) + (genC (4) / 2) := by
  have h : ¬ (fun t => TSL t) (pt 21) := by
    have := pt_21; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma cd_t_21_21d_s : (4) + (pt 21) + (pt 21) = 6 + 2 * √3 := by
  show (4) + (1 + √3) + (1 + √3) = 6 + 2 * √3; ring
lemma cd_t_21_21d_p : (pt 21) * (pt 21) = 4 + 2 * √3 := by
  show (1 + √3) * (1 + √3) = 4 + 2 * √3
  linear_combination (1) * s3sq
lemma cd_t_21_21d_v : mC (4) + mD (pt 21) + mD (pt 21) = 3 := by
  have h0 : mC (4) = 0 := mask_pos (Or.inl (by simp [TSS]))
  have e := cd_t_21_21d_s
  rw [h0, mD_21]
  simp only [genC, genD]; linarith

lemma mC_18 : mC (pt 18) = genC (pt 18) + (genD (4 + √3) - (4377/10000 : ℝ)) := by
  have h : ¬ (fun t => TSS t ∨ TLL t) (pt 18) := by
    have := pt_18; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mC, mask_neg h, fC, corr_pt]; rfl

lemma mD_12 : mD (pt 12) = genD (pt 12) + ((4377/10000 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 12) := by
    have := pt_12; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma cd_18_t_12_s : (pt 18) + (4 + √3) + (pt 12) = 6 + 2 * √3 := by
  show ((16 + 9 * √3) / 13) + (4 + √3) + ((10 + 4 * √3) / 13) = 6 + 2 * √3; ring
lemma cd_18_t_12_p : (4 + √3) * (pt 12) = 4 + 2 * √3 := by
  show (4 + √3) * ((10 + 4 * √3) / 13) = 4 + 2 * √3
  linear_combination (4/13) * s3sq
lemma cd_18_t_12_v : mC (pt 18) + mD (4 + √3) + mD (pt 12) = 3 := by
  have h1 : mD (4 + √3) = 0 := mask_pos (by simp [TSL])
  have e := cd_18_t_12_s
  rw [mC_18, h1, mD_12]
  simp only [genC, genD]; linarith

lemma mC_2 : mC (pt 2) = genC (pt 2) + (genD (5 + 2 * √3) - (166/625 : ℝ)) := by
  have h : ¬ (fun t => TSS t ∨ TLL t) (pt 2) := by
    have := pt_2; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mC, mask_neg h, fC, corr_pt]; rfl

lemma mD_6 : mD (pt 6) = genD (pt 6) + ((166/625 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 6) := by
    have := pt_6; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma cd_2_t_6_s : (pt 2) + (5 + 2 * √3) + (pt 6) = 6 + 2 * √3 := by
  show ((5 - 2 * √3) / 13) + (5 + 2 * √3) + ((8 + 2 * √3) / 13) = 6 + 2 * √3; ring
lemma cd_2_t_6_p : (5 + 2 * √3) * (pt 6) = 4 + 2 * √3 := by
  show (5 + 2 * √3) * ((8 + 2 * √3) / 13) = 4 + 2 * √3
  linear_combination (4/13) * s3sq
lemma cd_2_t_6_v : mC (pt 2) + mD (5 + 2 * √3) + mD (pt 6) = 3 := by
  have h1 : mD (5 + 2 * √3) = 0 := mask_pos (by simp [TSL])
  have e := cd_2_t_6_s
  rw [mC_2, h1, mD_6]
  simp only [genC, genD]; linarith

lemma mC_25 : mC (pt 25) = genC (pt 25) + ((-2243/5000 : ℝ)) := by
  have h : ¬ (fun t => TSS t ∨ TLL t) (pt 25) := by
    have := pt_25; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mC, mask_neg h, fC, corr_pt]; rfl

lemma mD_22 : mD (pt 22) = genD (pt 22) + ((4041/5000 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 22) := by
    have := pt_22; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma mD_19 : mD (pt 19) = genD (pt 19) + ((-899/2500 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 19) := by
    have := pt_19; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma cd_25_22_19_s : (pt 25) + (pt 22) + (pt 19) = 6 + 2 * √3 := by
  show (6 + 2 * √3 - (2 + √3 + rA) / 2 - (3 * ((2 + √3 - rA) / 2))) + ((2 + √3 + rA) / 2) + (3 * ((2 + √3 - rA) / 2)) = 6 + 2 * √3; ring
lemma cd_25_22_19_p : (pt 22) * (pt 19) = 4 + 2 * √3 := by
  show ((2 + √3 + rA) / 2) * (3 * ((2 + √3 - rA) / 2)) = 4 + 2 * √3
  linear_combination (-3/4) * rA_sq + (3/4) * s3sq
lemma cd_25_22_19_v : mC (pt 25) + mD (pt 22) + mD (pt 19) = 3 := by
  have e := cd_25_22_19_s
  rw [mC_25, mD_22, mD_19]
  simp only [genC, genD]; linarith

lemma mC_0 : mC (pt 0) = genC (pt 0) + ((-9233/10000 : ℝ)) := by
  have h : ¬ (fun t => TSS t ∨ TLL t) (pt 0) := by
    have := pt_0; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mC, mask_neg h, fC, corr_pt]; rfl

lemma mD_4 : mD (pt 4) = genD (pt 4) + ((8007/10000 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 4) := by
    have := pt_4; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma mD_39 : mD (pt 39) = genD (pt 39) + ((613/5000 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 39) := by
    have := pt_39; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma cd_0_4_39_s : (pt 0) + (pt 4) + (pt 39) = 6 + 2 * √3 := by
  show (6 + 2 * √3 - (2 + √3 - rA) / 2 - (3 * ((2 + √3 + rA) / 2))) + ((2 + √3 - rA) / 2) + (3 * ((2 + √3 + rA) / 2)) = 6 + 2 * √3; ring
lemma cd_0_4_39_p : (pt 4) * (pt 39) = 4 + 2 * √3 := by
  show ((2 + √3 - rA) / 2) * (3 * ((2 + √3 + rA) / 2)) = 4 + 2 * √3
  linear_combination (-3/4) * rA_sq + (3/4) * s3sq
lemma cd_0_4_39_v : mC (pt 0) + mD (pt 4) + mD (pt 39) = 3 := by
  have e := cd_0_4_39_s
  rw [mC_0, mD_4, mD_39]
  simp only [genC, genD]; linarith

lemma mC_20 : mC (pt 20) = genC (pt 20) + ((-1333/5000 : ℝ)) := by
  have h : ¬ (fun t => TSS t ∨ TLL t) (pt 20) := by
    have := pt_20; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mC, mask_neg h, fC, corr_pt]; rfl

lemma mD_13 : mD (pt 13) = genD (pt 13) + ((1761/5000 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 13) := by
    have := pt_13; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma mD_28 : mD (pt 28) = genD (pt 28) + ((-107/1250 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 28) := by
    have := pt_28; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma cd_20_13_28_s : (pt 20) + (pt 13) + (pt 28) = 6 + 2 * √3 := by
  show (6 + 2 * √3 - (1 + √3) / 2 - (2 * (1 + √3))) + ((1 + √3) / 2) + (2 * (1 + √3)) = 6 + 2 * √3; ring
lemma cd_20_13_28_p : (pt 13) * (pt 28) = 4 + 2 * √3 := by
  show ((1 + √3) / 2) * (2 * (1 + √3)) = 4 + 2 * √3
  linear_combination (1) * s3sq
lemma cd_20_13_28_v : mC (pt 20) + mD (pt 13) + mD (pt 28) = 3 := by
  have e := cd_20_13_28_s
  rw [mC_20, mD_13, mD_28]
  simp only [genC, genD]; linarith

lemma mC_1 : mC (pt 1) = genC (pt 1) + ((-4629/5000 : ℝ)) := by
  have h : ¬ (fun t => TSS t ∨ TLL t) (pt 1) := by
    have := pt_1; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h)) <;> linarith
  rw [mC, mask_neg h, fC, corr_pt]; rfl

lemma mD_38 : mD (pt 38) = genD (pt 38) + ((4043/5000 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 38) := by
    have := pt_38; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma mD_5 : mD (pt 5) = genD (pt 5) + ((293/2500 : ℝ)) := by
  have h : ¬ (fun t => TSL t) (pt 5) := by
    have := pt_5; have s1 := s3_lo; have s2 := s3_hi
    simp only [TSS, TLL, TSL]
    rintro (h | h | h | h | h | h) <;> linarith
  rw [mD, mask_neg h, fD, corr_pt]; rfl

lemma cd_1_38_5_s : (pt 1) + (pt 38) + (pt 5) = 6 + 2 * √3 := by
  show (6 + 2 * √3 - (5 + 3 * √3 + rB1) / 2 - (1 + √3 - (2 - √3) * rB1)) + ((5 + 3 * √3 + rB1) / 2) + (1 + √3 - (2 - √3) * rB1) = 6 + 2 * √3; ring
lemma cd_1_38_5_p : (pt 38) * (pt 5) = 4 + 2 * √3 := by
  show ((5 + 3 * √3 + rB1) / 2) * (1 + √3 - (2 - √3) * rB1) = 4 + 2 * √3
  linear_combination (√3/2 - 1) * rB1_sq + (3*rB1/2 + 17/2) * s3sq
lemma cd_1_38_5_v : mC (pt 1) + mD (pt 38) + mD (pt 5) = 3 := by
  have e := cd_1_38_5_s
  rw [mC_1, mD_38, mD_5]
  simp only [genC, genD]; linarith

lemma mA_gen {t : ℝ} (h : ¬ (TSS t ∨ TSL t)) (h4 : t ≠ pt 4) (h13 : t ≠ pt 13) (h22 : t ≠ pt 22) : mA t = genA t := by
  have h' : ¬ (fun t => TSS t ∨ TSL t) t := h
  rw [mA, mask_neg h', fA, corr_zero, add_zero]
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h4
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h13
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h22
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi

lemma mB_gen {t : ℝ} (h : ¬ (TLL t ∨ TSL t)) (h3 : t ≠ pt 3) (h14 : t ≠ pt 14) (h16 : t ≠ pt 16) (h17 : t ≠ pt 17) (h29 : t ≠ pt 29) (h38 : t ≠ pt 38) : mB t = genB t := by
  have h' : ¬ (fun t => TLL t ∨ TSL t) t := h
  rw [mB, mask_neg h', fB, corr_zero, add_zero]
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h3
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h14
  · exact absurd rfl hi
  · exact h16
  · exact h17
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h29
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h38
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi

lemma mC_gen {t : ℝ} (h : ¬ (TSS t ∨ TLL t)) (h0 : t ≠ pt 0) (h1 : t ≠ pt 1) (h2 : t ≠ pt 2) (h18 : t ≠ pt 18) (h20 : t ≠ pt 20) (h25 : t ≠ pt 25) : mC t = genC t := by
  have h' : ¬ (fun t => TSS t ∨ TLL t) t := h
  rw [mC, mask_neg h', fC, corr_zero, add_zero]
  intro i hi
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h18
  · exact absurd rfl hi
  · exact h20
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h25
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi

lemma mD_gen {t : ℝ} (h : ¬ (TSL t)) (h4 : t ≠ pt 4) (h5 : t ≠ pt 5) (h6 : t ≠ pt 6) (h8 : t ≠ pt 8) (h11 : t ≠ pt 11) (h12 : t ≠ pt 12) (h13 : t ≠ pt 13) (h15 : t ≠ pt 15) (h19 : t ≠ pt 19) (h21 : t ≠ pt 21) (h22 : t ≠ pt 22) (h27 : t ≠ pt 27) (h28 : t ≠ pt 28) (h30 : t ≠ pt 30) (h36 : t ≠ pt 36) (h38 : t ≠ pt 38) (h39 : t ≠ pt 39) : mD t = genD t := by
  have h' : ¬ (fun t => TSL t) t := h
  rw [mD, mask_neg h', fD, corr_zero, add_zero]
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h4
  · exact h5
  · exact h6
  · exact absurd rfl hi
  · exact h8
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h11
  · exact h12
  · exact h13
  · exact absurd rfl hi
  · exact h15
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h19
  · exact absurd rfl hi
  · exact h21
  · exact h22
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h27
  · exact h28
  · exact absurd rfl hi
  · exact h30
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact h36
  · exact absurd rfl hi
  · exact h38
  · exact h39
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi

lemma c3A_sp {t1 t2 t3 : ℝ} (p1 : 0 < t1) (hs : t1 + t2 + t3 = 5 + √3) (hp : t1 * t2 * t3 = 4 + 2 * √3)
    (h : t1 = 3 ∨ t1 = pt 22 ∨ t1 = pt 4 ∨ t1 = 4 ∨ t1 = pt 13) : mA t1 + mA t2 + mA t3 = 3 := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · have h0 := trA_t_22_4_s; have h1 := trA_t_22_4_p; have h2 := trA_t_22_4_v
    rcases tri p1.ne' hs hp (u2 := pt 22) (u3 := pt 4) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := trA_t_22_4_s; have h1 := trA_t_22_4_p; have h2 := trA_t_22_4_v
    rcases tri p1.ne' hs hp (u2 := 3) (u3 := pt 4) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := trA_t_22_4_s; have h1 := trA_t_22_4_p; have h2 := trA_t_22_4_v
    rcases tri p1.ne' hs hp (u2 := 3) (u3 := pt 22) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := trA_t_13_13_s; have h1 := trA_t_13_13_p; have h2 := trA_t_13_13_v
    rcases tri p1.ne' hs hp (u2 := pt 13) (u3 := pt 13) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := trA_t_13_13_s; have h1 := trA_t_13_13_p; have h2 := trA_t_13_13_v
    rcases tri p1.ne' hs hp (u2 := 4) (u3 := pt 13) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith

lemma c3A_T {t1 t2 t3 : ℝ} (p1 : 0 < t1) (p2 : 0 < t2) (p3 : 0 < t3) (b1 : t1 ≤ 4)
    (o1 : t1 ≠ 1) (o1' : t1 ≠ 2 + √3) (o2 : t2 ≠ 1) (o3 : t3 ≠ 1)
    (hs : t1 + t2 + t3 = 5 + √3) (hp : t1 * t2 * t3 = 4 + 2 * √3)
    (h : TSS t1 ∨ TSL t1) : t1 = 3 ∨ t1 = pt 22 ∨ t1 = pt 4 ∨ t1 = 4 ∨ t1 = pt 13 := by
  have s1 := s3_lo; have s2 := s3_hi
  simp only [TSS, TLL, TSL] at h
  rcases h with (h | h | h | h | h | h) | (h | h | h | h | h | h)
  · exfalso; subst h
    have h1 : t2 + t3 = 3 + 2 * √3 := by linarith
    have h2 : (2 - √3) * (t2 * t3) = 4 + 2 * √3 := by linarith
    have h3 : 4 * (t2 * t3) ≤ (t2 + t3) ^ 2 := by nlinarith [sq_nonneg (t2 - t3)]
    rw [h1] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 - √3 by linarith)
    nlinarith [s3sq]
  · exact absurd h o1
  · exfalso; subst h
    rcases tri p1.ne' hs hp (u2 := 1) (u3 := 2 + √3) (by ring) (by ring) with ⟨e2, e3⟩ | ⟨e2, e3⟩
    · exact o2 e2
    · exact o3 e3
  · exact Or.inl h
  · exact absurd h o1'
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact absurd h o1
  · exfalso; subst h
    rcases tri p1.ne' hs hp (u2 := 1) (u3 := 2 + √3) (by ring) (by ring) with ⟨e2, e3⟩ | ⟨e2, e3⟩
    · exact o2 e2
    · exact o3 e3
  · exact absurd h o1'
  · linarith
  · linarith
  · linarith

/-- **Condition (C3)**, pattern A. -/
theorem c3A {t1 t2 t3 : ℝ} (p1 : 0 < t1) (p2 : 0 < t2) (p3 : 0 < t3) (b1 : t1 ≤ 4) (b2 : t2 ≤ 4) (b3 : t3 ≤ 4)
    (o1 : t1 ≠ 1) (o2 : t2 ≠ 1) (o3 : t3 ≠ 1) (q1 : t1 ≠ 2 + √3) (q2 : t2 ≠ 2 + √3) (q3 : t3 ≠ 2 + √3)
    (hs : t1 + t2 + t3 = 5 + √3) (hp : t1 * t2 * t3 = 4 + 2 * √3) : mA t1 + mA t2 + mA t3 = 3 := by
  by_cases h1 : t1 = 3 ∨ t1 = pt 22 ∨ t1 = pt 4 ∨ t1 = 4 ∨ t1 = pt 13
  · exact c3A_sp p1 hs hp h1
  by_cases h2 : t2 = 3 ∨ t2 = pt 22 ∨ t2 = pt 4 ∨ t2 = 4 ∨ t2 = pt 13
  · linarith [c3A_sp (t1 := t2) (t2 := t1) (t3 := t3) p2 (by linarith) (by linarith) h2]
  by_cases h3 : t3 = 3 ∨ t3 = pt 22 ∨ t3 = pt 4 ∨ t3 = 4 ∨ t3 = pt 13
  · linarith [c3A_sp (t1 := t3) (t2 := t1) (t3 := t2) p3 (by linarith) (by linarith) h3]
  have g1 := fun h => h1 (c3A_T p1 p2 p3 b1 o1 q1 o2 o3 hs hp h)
  have g2 := fun h => h2 (c3A_T (t1 := t2) (t2 := t1) (t3 := t3) p2 p1 p3 b2 o2 q2 o1 o3 (by linarith) (by linarith) h)
  have g3 := fun h => h3 (c3A_T (t1 := t3) (t2 := t1) (t3 := t2) p3 p1 p2 b3 o3 q3 o1 o2 (by linarith) (by linarith) h)
  push Not at h1 h2 h3
  rw [mA_gen g1 (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)), mA_gen g2 (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)), mA_gen g3 (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto))]
  simp only [genA]; linarith

lemma c3B_sp {t1 t2 t3 : ℝ} (p1 : 0 < t1) (hs : t1 + t2 + t3 = 7 + 3 * √3) (hp : t1 * t2 * t3 = 14 + 8 * √3)
    (h : t1 = 2 ∨ t1 = pt 38 ∨ t1 = pt 16 ∨ t1 = 4 + √3 ∨ t1 = pt 29 ∨ t1 = pt 3 ∨ t1 = 5 + 2 * √3 ∨ t1 = pt 17 ∨ t1 = pt 14) : mB t1 + mB t2 + mB t3 = 3 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := trB_t_38_16_s; have h1 := trB_t_38_16_p; have h2 := trB_t_38_16_v
    rcases tri p1.ne' hs hp (u2 := pt 38) (u3 := pt 16) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := trB_t_38_16_s; have h1 := trB_t_38_16_p; have h2 := trB_t_38_16_v
    rcases tri p1.ne' hs hp (u2 := 2) (u3 := pt 16) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := trB_t_38_16_s; have h1 := trB_t_38_16_p; have h2 := trB_t_38_16_v
    rcases tri p1.ne' hs hp (u2 := 2) (u3 := pt 38) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := trB_t_29_3_s; have h1 := trB_t_29_3_p; have h2 := trB_t_29_3_v
    rcases tri p1.ne' hs hp (u2 := pt 29) (u3 := pt 3) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := trB_t_29_3_s; have h1 := trB_t_29_3_p; have h2 := trB_t_29_3_v
    rcases tri p1.ne' hs hp (u2 := 4 + √3) (u3 := pt 3) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := trB_t_29_3_s; have h1 := trB_t_29_3_p; have h2 := trB_t_29_3_v
    rcases tri p1.ne' hs hp (u2 := 4 + √3) (u3 := pt 29) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := trB_t_17_14_s; have h1 := trB_t_17_14_p; have h2 := trB_t_17_14_v
    rcases tri p1.ne' hs hp (u2 := pt 17) (u3 := pt 14) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := trB_t_17_14_s; have h1 := trB_t_17_14_p; have h2 := trB_t_17_14_v
    rcases tri p1.ne' hs hp (u2 := 5 + 2 * √3) (u3 := pt 14) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := trB_t_17_14_s; have h1 := trB_t_17_14_p; have h2 := trB_t_17_14_v
    rcases tri p1.ne' hs hp (u2 := 5 + 2 * √3) (u3 := pt 17) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith

lemma c3B_T {t1 t2 t3 : ℝ} (p1 : 0 < t1) (p2 : 0 < t2) (p3 : 0 < t3)
    (o1 : t1 ≠ 1) (o1' : t1 ≠ 2 + √3) (o2 : t2 ≠ 1) (o3 : t3 ≠ 1)
    (hs : t1 + t2 + t3 = 7 + 3 * √3) (hp : t1 * t2 * t3 = 14 + 8 * √3)
    (h : TLL t1 ∨ TSL t1) : t1 = 2 ∨ t1 = pt 38 ∨ t1 = pt 16 ∨ t1 = 4 + √3 ∨ t1 = pt 29 ∨ t1 = pt 3 ∨ t1 = 5 + 2 * √3 ∨ t1 = pt 17 ∨ t1 = pt 14 := by
  have s1 := s3_lo; have s2 := s3_hi
  simp only [TSS, TLL, TSL] at h
  have hq : t1 = 4 + 2 * √3 → False := by
    intro h; subst h
    rcases tri p1.ne' hs hp (u2 := 1) (u3 := 2 + √3) (by ring) (by linear_combination 2 * s3sq) with ⟨e2, e3⟩ | ⟨e2, e3⟩
    · exact o2 e2
    · exact o3 e3
  rcases h with (h | h | h | h | h | h) | (h | h | h | h | h | h)
  · exact absurd h o1
  · exact absurd h o1'
  · exact (hq h).elim
  · exfalso; subst h
    have h1 : t2 + t3 = 1 := by linarith
    have h2 : (6 + 3 * √3) * (t2 * t3) = 14 + 8 * √3 := by linarith
    have h3 : 4 * (t2 * t3) ≤ (t2 + t3) ^ 2 := by nlinarith [sq_nonneg (t2 - t3)]
    rw [h1] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 6 + 3 * √3 by linarith)
    linarith
  · linarith
  · linarith
  · exact absurd h o1
  · tauto
  · exact absurd h o1'
  · tauto
  · exact (hq h).elim
  · tauto

/-- **Condition (C3)**, pattern B. -/
theorem c3B {t1 t2 t3 : ℝ} (p1 : 0 < t1) (p2 : 0 < t2) (p3 : 0 < t3)
    (o1 : t1 ≠ 1) (o2 : t2 ≠ 1) (o3 : t3 ≠ 1) (q1 : t1 ≠ 2 + √3) (q2 : t2 ≠ 2 + √3) (q3 : t3 ≠ 2 + √3)
    (hs : t1 + t2 + t3 = 7 + 3 * √3) (hp : t1 * t2 * t3 = 14 + 8 * √3) : mB t1 + mB t2 + mB t3 = 3 := by
  by_cases h1 : t1 = 2 ∨ t1 = pt 38 ∨ t1 = pt 16 ∨ t1 = 4 + √3 ∨ t1 = pt 29 ∨ t1 = pt 3 ∨ t1 = 5 + 2 * √3 ∨ t1 = pt 17 ∨ t1 = pt 14
  · exact c3B_sp p1 hs hp h1
  by_cases h2 : t2 = 2 ∨ t2 = pt 38 ∨ t2 = pt 16 ∨ t2 = 4 + √3 ∨ t2 = pt 29 ∨ t2 = pt 3 ∨ t2 = 5 + 2 * √3 ∨ t2 = pt 17 ∨ t2 = pt 14
  · linarith [c3B_sp (t1 := t2) (t2 := t1) (t3 := t3) p2 (by linarith) (by linarith) h2]
  by_cases h3 : t3 = 2 ∨ t3 = pt 38 ∨ t3 = pt 16 ∨ t3 = 4 + √3 ∨ t3 = pt 29 ∨ t3 = pt 3 ∨ t3 = 5 + 2 * √3 ∨ t3 = pt 17 ∨ t3 = pt 14
  · linarith [c3B_sp (t1 := t3) (t2 := t1) (t3 := t2) p3 (by linarith) (by linarith) h3]
  have g1 := fun h => h1 (c3B_T p1 p2 p3 o1 q1 o2 o3 hs hp h)
  have g2 := fun h => h2 (c3B_T (t1 := t2) (t2 := t1) (t3 := t3) p2 p1 p3 o2 q2 o1 o3 (by linarith) (by linarith) h)
  have g3 := fun h => h3 (c3B_T (t1 := t3) (t2 := t1) (t3 := t2) p3 p1 p2 o3 q3 o1 o2 (by linarith) (by linarith) h)
  push Not at h1 h2 h3
  rw [mB_gen g1 (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)), mB_gen g2 (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)), mB_gen g3 (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto)) (fun h => absurd h (by tauto))]
  simp only [genB]; linarith

lemma c3CD_sp1 {t1 t2 t3 : ℝ} (hs : t1 + t2 + t3 = 6 + 2 * √3) (hp : t2 * t3 = 4 + 2 * √3)
    (h : t1 = 2 - √3 ∨ t1 = 2 ∨ t1 = 3 ∨ t1 = 4 ∨ t1 = pt 18 ∨ t1 = pt 2 ∨ t1 = pt 25 ∨ t1 = pt 0 ∨ t1 = pt 20 ∨ t1 = pt 1) : mC t1 + mD t2 + mD t3 = 3 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := cd_t_36_8a_s; have h1 := cd_t_36_8a_p; have h2 := cd_t_36_8a_v
    rcases tri (t1 := 1) (t2 := t2) (t3 := t3) (u2 := pt 36) (u3 := pt 8) one_ne_zero
      (s := 1 + (6 + 2 * √3 - (2 - √3))) (p := 4 + 2 * √3) (by linarith) (by linarith) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := cd_t_30_11b_s; have h1 := cd_t_30_11b_p; have h2 := cd_t_30_11b_v
    rcases tri (t1 := 1) (t2 := t2) (t3 := t3) (u2 := pt 30) (u3 := pt 11) one_ne_zero
      (s := 1 + (6 + 2 * √3 - (2))) (p := 4 + 2 * √3) (by linarith) (by linarith) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := cd_t_27_15c_s; have h1 := cd_t_27_15c_p; have h2 := cd_t_27_15c_v
    rcases tri (t1 := 1) (t2 := t2) (t3 := t3) (u2 := pt 27) (u3 := pt 15) one_ne_zero
      (s := 1 + (6 + 2 * √3 - (3))) (p := 4 + 2 * √3) (by linarith) (by linarith) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := cd_t_21_21d_s; have h1 := cd_t_21_21d_p; have h2 := cd_t_21_21d_v
    rcases tri (t1 := 1) (t2 := t2) (t3 := t3) (u2 := pt 21) (u3 := pt 21) one_ne_zero
      (s := 1 + (6 + 2 * √3 - (4))) (p := 4 + 2 * √3) (by linarith) (by linarith) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := cd_18_t_12_s; have h1 := cd_18_t_12_p; have h2 := cd_18_t_12_v
    rcases tri (t1 := 1) (t2 := t2) (t3 := t3) (u2 := 4 + √3) (u3 := pt 12) one_ne_zero
      (s := 1 + (6 + 2 * √3 - (pt 18))) (p := 4 + 2 * √3) (by linarith) (by linarith) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := cd_2_t_6_s; have h1 := cd_2_t_6_p; have h2 := cd_2_t_6_v
    rcases tri (t1 := 1) (t2 := t2) (t3 := t3) (u2 := 5 + 2 * √3) (u3 := pt 6) one_ne_zero
      (s := 1 + (6 + 2 * √3 - (pt 2))) (p := 4 + 2 * √3) (by linarith) (by linarith) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := cd_25_22_19_s; have h1 := cd_25_22_19_p; have h2 := cd_25_22_19_v
    rcases tri (t1 := 1) (t2 := t2) (t3 := t3) (u2 := pt 22) (u3 := pt 19) one_ne_zero
      (s := 1 + (6 + 2 * √3 - (pt 25))) (p := 4 + 2 * √3) (by linarith) (by linarith) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := cd_0_4_39_s; have h1 := cd_0_4_39_p; have h2 := cd_0_4_39_v
    rcases tri (t1 := 1) (t2 := t2) (t3 := t3) (u2 := pt 4) (u3 := pt 39) one_ne_zero
      (s := 1 + (6 + 2 * √3 - (pt 0))) (p := 4 + 2 * √3) (by linarith) (by linarith) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := cd_20_13_28_s; have h1 := cd_20_13_28_p; have h2 := cd_20_13_28_v
    rcases tri (t1 := 1) (t2 := t2) (t3 := t3) (u2 := pt 13) (u3 := pt 28) one_ne_zero
      (s := 1 + (6 + 2 * √3 - (pt 20))) (p := 4 + 2 * √3) (by linarith) (by linarith) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith
  · have h0 := cd_1_38_5_s; have h1 := cd_1_38_5_p; have h2 := cd_1_38_5_v
    rcases tri (t1 := 1) (t2 := t2) (t3 := t3) (u2 := pt 38) (u3 := pt 5) one_ne_zero
      (s := 1 + (6 + 2 * √3 - (pt 1))) (p := 4 + 2 * √3) (by linarith) (by linarith) (by linarith) (by linarith) with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
    · rw [e2, e3]; linarith

lemma c3CD_sp2 {t1 t2 t3 : ℝ} (p2 : 0 < t2) (hs : t1 + t2 + t3 = 6 + 2 * √3) (hp : t2 * t3 = 4 + 2 * √3)
    (h : t2 = pt 36 ∨ t2 = pt 8 ∨ t2 = pt 30 ∨ t2 = pt 11 ∨ t2 = pt 27 ∨ t2 = pt 15 ∨ t2 = pt 21 ∨ t2 = 4 + √3 ∨ t2 = pt 12 ∨ t2 = 5 + 2 * √3 ∨ t2 = pt 6 ∨ t2 = pt 22 ∨ t2 = pt 19 ∨ t2 = pt 4 ∨ t2 = pt 39 ∨ t2 = pt 13 ∨ t2 = pt 28 ∨ t2 = pt 38 ∨ t2 = pt 5) : mC t1 + mD t2 + mD t3 = 3 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := cd_t_36_8a_s; have h1 := cd_t_36_8a_p; have h2 := cd_t_36_8a_v
    have e3 : t3 = pt 8 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = 2 - √3 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_t_36_8a_s; have h1 := cd_t_36_8a_p; have h2 := cd_t_36_8a_v
    have e3 : t3 = pt 36 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = 2 - √3 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_t_30_11b_s; have h1 := cd_t_30_11b_p; have h2 := cd_t_30_11b_v
    have e3 : t3 = pt 11 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = 2 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_t_30_11b_s; have h1 := cd_t_30_11b_p; have h2 := cd_t_30_11b_v
    have e3 : t3 = pt 30 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = 2 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_t_27_15c_s; have h1 := cd_t_27_15c_p; have h2 := cd_t_27_15c_v
    have e3 : t3 = pt 15 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = 3 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_t_27_15c_s; have h1 := cd_t_27_15c_p; have h2 := cd_t_27_15c_v
    have e3 : t3 = pt 27 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = 3 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_t_21_21d_s; have h1 := cd_t_21_21d_p; have h2 := cd_t_21_21d_v
    have e3 : t3 = pt 21 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = 4 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_18_t_12_s; have h1 := cd_18_t_12_p; have h2 := cd_18_t_12_v
    have e3 : t3 = pt 12 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = pt 18 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_18_t_12_s; have h1 := cd_18_t_12_p; have h2 := cd_18_t_12_v
    have e3 : t3 = 4 + √3 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = pt 18 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_2_t_6_s; have h1 := cd_2_t_6_p; have h2 := cd_2_t_6_v
    have e3 : t3 = pt 6 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = pt 2 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_2_t_6_s; have h1 := cd_2_t_6_p; have h2 := cd_2_t_6_v
    have e3 : t3 = 5 + 2 * √3 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = pt 2 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_25_22_19_s; have h1 := cd_25_22_19_p; have h2 := cd_25_22_19_v
    have e3 : t3 = pt 19 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = pt 25 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_25_22_19_s; have h1 := cd_25_22_19_p; have h2 := cd_25_22_19_v
    have e3 : t3 = pt 22 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = pt 25 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_0_4_39_s; have h1 := cd_0_4_39_p; have h2 := cd_0_4_39_v
    have e3 : t3 = pt 39 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = pt 0 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_0_4_39_s; have h1 := cd_0_4_39_p; have h2 := cd_0_4_39_v
    have e3 : t3 = pt 4 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = pt 0 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_20_13_28_s; have h1 := cd_20_13_28_p; have h2 := cd_20_13_28_v
    have e3 : t3 = pt 28 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = pt 20 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_20_13_28_s; have h1 := cd_20_13_28_p; have h2 := cd_20_13_28_v
    have e3 : t3 = pt 13 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = pt 20 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_1_38_5_s; have h1 := cd_1_38_5_p; have h2 := cd_1_38_5_v
    have e3 : t3 = pt 5 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = pt 1 := by linarith
    rw [e1, e3]; linarith
  · have h0 := cd_1_38_5_s; have h1 := cd_1_38_5_p; have h2 := cd_1_38_5_v
    have e3 : t3 = pt 38 := mul_left_cancel₀ p2.ne' (by linarith)
    have e1 : t1 = pt 1 := by linarith
    rw [e1, e3]; linarith

lemma c3CD_T1 {t1 : ℝ} (b1 : t1 ≤ 4) (o1 : t1 ≠ 1) (q1 : t1 ≠ 2 + √3) (h : TSS t1 ∨ TLL t1) : t1 = 2 - √3 ∨ t1 = 2 ∨ t1 = 3 ∨ t1 = 4 ∨ t1 = pt 18 ∨ t1 = pt 2 ∨ t1 = pt 25 ∨ t1 = pt 0 ∨ t1 = pt 20 ∨ t1 = pt 1 := by
  have s1 := s3_lo; have s2 := s3_hi
  simp only [TSS, TLL] at h
  rcases h with (h | h | h | h | h | h) | (h | h | h | h | h | h)
  · tauto
  · exact absurd h o1
  · tauto
  · tauto
  · exact absurd h q1
  · tauto
  · exact absurd h o1
  · exact absurd h q1
  · linarith
  · linarith
  · linarith
  · linarith

lemma c3CD_T2 {t2 t3 : ℝ} (p2 : 0 < t2) (o2 : t2 ≠ 1) (q2 : t2 ≠ 2 + √3) (o3 : t3 ≠ 1) (q3 : t3 ≠ 2 + √3)
    (hp : t2 * t3 = 4 + 2 * √3) (h : TSL t2) : t2 = pt 36 ∨ t2 = pt 8 ∨ t2 = pt 30 ∨ t2 = pt 11 ∨ t2 = pt 27 ∨ t2 = pt 15 ∨ t2 = pt 21 ∨ t2 = 4 + √3 ∨ t2 = pt 12 ∨ t2 = 5 + 2 * √3 ∨ t2 = pt 6 ∨ t2 = pt 22 ∨ t2 = pt 19 ∨ t2 = pt 4 ∨ t2 = pt 39 ∨ t2 = pt 13 ∨ t2 = pt 28 ∨ t2 = pt 38 ∨ t2 = pt 5 := by
  simp only [TSL] at h
  rcases h with (h | h | h | h | h | h)
  · exact absurd h o2
  · subst h; exact absurd (mul_left_cancel₀ p2.ne' (by linarith)) q3
  · exact absurd h q2
  · tauto
  · subst h; exact absurd (mul_left_cancel₀ p2.ne' (by linarith)) o3
  · tauto

/-- **Condition (C3)**, pattern CD. -/
theorem c3CD {t1 t2 t3 : ℝ} (p2 : 0 < t2) (p3 : 0 < t3) (b1 : t1 ≤ 4)
    (o1 : t1 ≠ 1) (o2 : t2 ≠ 1) (o3 : t3 ≠ 1) (q1 : t1 ≠ 2 + √3) (q2 : t2 ≠ 2 + √3) (q3 : t3 ≠ 2 + √3)
    (hs : t1 + t2 + t3 = 6 + 2 * √3) (hp : t2 * t3 = 4 + 2 * √3) : mC t1 + mD t2 + mD t3 = 3 := by
  by_cases h1 : t1 = 2 - √3 ∨ t1 = 2 ∨ t1 = 3 ∨ t1 = 4 ∨ t1 = pt 18 ∨ t1 = pt 2 ∨ t1 = pt 25 ∨ t1 = pt 0 ∨ t1 = pt 20 ∨ t1 = pt 1
  · exact c3CD_sp1 hs hp h1
  by_cases h2 : t2 = pt 36 ∨ t2 = pt 8 ∨ t2 = pt 30 ∨ t2 = pt 11 ∨ t2 = pt 27 ∨ t2 = pt 15 ∨ t2 = pt 21 ∨ t2 = 4 + √3 ∨ t2 = pt 12 ∨ t2 = 5 + 2 * √3 ∨ t2 = pt 6 ∨ t2 = pt 22 ∨ t2 = pt 19 ∨ t2 = pt 4 ∨ t2 = pt 39 ∨ t2 = pt 13 ∨ t2 = pt 28 ∨ t2 = pt 38 ∨ t2 = pt 5
  · exact c3CD_sp2 p2 hs hp h2
  by_cases h3 : t3 = pt 36 ∨ t3 = pt 8 ∨ t3 = pt 30 ∨ t3 = pt 11 ∨ t3 = pt 27 ∨ t3 = pt 15 ∨ t3 = pt 21 ∨ t3 = 4 + √3 ∨ t3 = pt 12 ∨ t3 = 5 + 2 * √3 ∨ t3 = pt 6 ∨ t3 = pt 22 ∨ t3 = pt 19 ∨ t3 = pt 4 ∨ t3 = pt 39 ∨ t3 = pt 13 ∨ t3 = pt 28 ∨ t3 = pt 38 ∨ t3 = pt 5
  · linarith [c3CD_sp2 (t1 := t1) (t2 := t3) (t3 := t2) p3 (by linarith) (by linarith) h3]
  have g1 := fun h => h1 (c3CD_T1 b1 o1 q1 h)
  have g2 := fun h => h2 (c3CD_T2 p2 o2 q2 o3 q3 hp h)
  have g3 := fun h => h3 (c3CD_T2 p3 o3 q3 o2 q2 (by linarith) h)
  simp only [not_or] at h1 h2 h3
  obtain ⟨_, _, _, _, u18, u2, u25, u0, u20, u1⟩ := h1
  obtain ⟨v36, v8, v30, v11, v27, v15, v21, _, v12, _, v6, v22, v19, v4, v39, v13, v28, v38, v5⟩ := h2
  obtain ⟨w36, w8, w30, w11, w27, w15, w21, _, w12, _, w6, w22, w19, w4, w39, w13, w28, w38, w5⟩ := h3
  rw [mC_gen g1 u0 u1 u2 u18 u20 u25,
    mD_gen g2 v4 v5 v6 v8 v11 v12 v13 v15 v19 v21 v22 v27 v28 v30 v36 v38 v39,
    mD_gen g3 w4 w5 w6 w8 w11 w12 w13 w15 w19 w21 w22 w27 w28 w30 w36 w38 w39]
  simp only [genC, genD]; linarith

end Dodecagonal.Between
