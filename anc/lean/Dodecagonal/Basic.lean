import Mathlib

/-!
# Basic objects: `q`, `ζ`, the star `D`, resonance sums

We identify the plane with `ℂ`.  `Q = q² = 2 + √3`, `q = 2 cos(π/12)`, `ζ = e^{iπ/6}`.
The twenty-four vectors of `D` are `ζ^j` (`j < 12`) and `ζ^j (1 + ζ)` (`12 ≤ j+12 < 24`).
-/

open Complex Finset

namespace Dodecagonal

/-- `q² = 2 + √3`. -/
noncomputable def Q : ℝ := 2 + √3

/-- The long wavenumber `q = 2 cos (π/12)`. -/
noncomputable def q : ℝ := 2 * Real.cos (Real.pi / 12)

lemma sqrt3_sq : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
lemma sqrt3_pos : (0 : ℝ) < √3 := by positivity

lemma sqrt3_gt : (1.7320508075 : ℝ) < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt3_lt : √3 < (1.7320508076 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma Q_pos : 0 < Q := by unfold Q; positivity

lemma q_pos : 0 < q := by
  unfold q
  have : 0 < Real.cos (Real.pi / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith

lemma q_sq : q ^ 2 = Q := by
  unfold q Q
  have h : Real.cos (2 * (Real.pi / 12)) = 2 * Real.cos (Real.pi / 12) ^ 2 - 1 := Real.cos_two_mul _
  have h2 : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
  rw [h2, Real.cos_pi_div_six] at h
  nlinarith

lemma q_eq_sqrt : q = √Q := by
  rw [← q_sq, Real.sqrt_sq q_pos.le]

/-- `ζ = e^{iπ/6}`. -/
noncomputable def ζ : ℂ := ⟨√3 / 2, 1 / 2⟩

lemma ζ_eq_exp : ζ = Complex.exp (Real.pi / 6 * I) := by
  have : (Real.pi / 6 * I : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  apply Complex.ext <;> simp [ζ]

lemma ζ_re : ζ.re = √3 / 2 := rfl
lemma ζ_im : ζ.im = 1 / 2 := rfl

lemma ζ_sq : ζ ^ 2 = ⟨1 / 2, √3 / 2⟩ := by
  have := sqrt3_sq
  rw [pow_two]
  apply Complex.ext <;> simp [ζ, Complex.mul_re, Complex.mul_im] <;> nlinarith

lemma ζ_cube : ζ ^ 3 = I := by
  have := sqrt3_sq
  rw [pow_succ, ζ_sq]
  apply Complex.ext <;> simp [ζ, Complex.mul_re, Complex.mul_im] <;> nlinarith

lemma ζ_pow_four : ζ ^ 4 = ζ ^ 2 - 1 := by
  have := sqrt3_sq
  rw [show ζ ^ 4 = ζ ^ 3 * ζ by ring, ζ_cube, ζ_sq]
  apply Complex.ext <;> simp [ζ, Complex.mul_re, Complex.mul_im] <;> nlinarith

lemma ζ_pow_six : ζ ^ 6 = -1 := by
  rw [show ζ ^ 6 = ζ ^ 3 * ζ ^ 3 by ring, ζ_cube, I_mul_I]

lemma ζ_pow_twelve : ζ ^ 12 = 1 := by
  rw [show ζ ^ 12 = ζ ^ 6 * ζ ^ 6 by ring, ζ_pow_six]; ring

lemma ζ_ne_zero : ζ ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp [ζ] at this

lemma norm_ζ : ‖ζ‖ = 1 := by
  have h : ‖ζ‖ ^ 12 = 1 := by rw [← norm_pow, ζ_pow_twelve, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h

/-- The integer vectors representing `ℤ[ζ]` in the basis `1, ζ, ζ², ζ³`. -/
abbrev IV := ℤ × ℤ × ℤ × ℤ

/-- The complex number represented by an integer vector. -/
noncomputable def toC (v : IV) : ℂ :=
  (v.1 : ℂ) + v.2.1 * ζ + v.2.2.1 * ζ ^ 2 + v.2.2.2 * ζ ^ 3

/-- Multiplication by `ζ` on integer vectors. -/
def mulζ (v : IV) : IV := (-v.2.2.2, v.1, v.2.1 + v.2.2.2, v.2.2.1)

lemma toC_mulζ (v : IV) : toC (mulζ v) = ζ * toC v := by
  obtain ⟨a, b, c, d⟩ := v
  simp only [toC, mulζ]
  push_cast
  linear_combination (-(d : ℂ)) * ζ_pow_four

lemma toC_add (u v : IV) : toC (u + v) = toC u + toC v := by
  simp only [toC, Prod.fst_add, Prod.snd_add]; push_cast; ring

lemma toC_neg (u : IV) : toC (-u) = -toC u := by
  simp only [toC, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

lemma toC_zero : toC 0 = 0 := by simp [toC]

lemma toC_re (v : IV) : (toC v).re = v.1 + v.2.1 * (√3 / 2) + v.2.2.1 / 2 := by
  simp [toC, ζ_sq, ζ_cube, ζ_re, ζ_im]; ring
lemma toC_im (v : IV) : (toC v).im = v.2.1 / 2 + v.2.2.1 * (√3 / 2) + v.2.2.2 := by
  simp [toC, ζ_sq, ζ_cube, ζ_re, ζ_im]; ring

lemma irrational_sqrt3 : Irrational √3 := by
  have := Nat.Prime.irrational_sqrt (p := 3) (by norm_num)
  simpa using this

/-- `√3` is irrational: an integer relation `m + n √3 = 0` is trivial. -/
lemma int_sqrt3 {m n : ℤ} (h : (m : ℝ) + n * √3 = 0) : m = 0 ∧ n = 0 := by
  have hn : n = 0 := by
    by_contra hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    apply irrational_sqrt3
    refine ⟨(-m : ℚ) / n, ?_⟩
    push_cast
    field_simp
    linarith
  subst hn
  simp at h
  exact ⟨h, rfl⟩

lemma toC_eq_zero {v : IV} : toC v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    rw [toC_re] at h1
    rw [toC_im] at h2
    obtain ⟨a, b, c, d⟩ := v
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    have e1 := int_sqrt3 (m := 2 * a + c) (n := b) (by push_cast; linarith)
    have e2 := int_sqrt3 (m := b + 2 * d) (n := c) (by push_cast; linarith)
    have hb := e1.2; have hc := e2.2
    have ha : a = 0 := by omega
    have hd : d = 0 := by omega
    subst ha hb hc hd; rfl
  · rintro rfl; exact toC_zero

lemma toC_injective : Function.Injective toC := by
  intro u v h
  have : toC (u + -v) = 0 := by rw [toC_add, toC_neg, h]; ring
  have := toC_eq_zero.1 this
  exact add_neg_eq_zero.1 this

/-- Integer coordinates of the 24 vectors of `D`: indices `0..11` are `ζ^j`, indices
`12..23` are `ζ^j (1+ζ)`. -/
def Dvec (i : Fin 24) : IV :=
  if i.1 < 12 then mulζ^[i.1] (1, 0, 0, 0) else mulζ^[i.1 - 12] (1, 1, 0, 0)

/-- The vectors of `D` as complex numbers. -/
noncomputable def Dc (i : Fin 24) : ℂ := toC (Dvec i)

lemma toC_iterate (n : ℕ) (v : IV) : toC (mulζ^[n] v) = ζ ^ n * toC v := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', toC_mulζ, ih]; ring

lemma Dc_short (i : Fin 24) (h : i.1 < 12) : Dc i = ζ ^ i.1 := by
  simp only [Dc, Dvec, h, ite_true, toC_iterate]; simp [toC]

lemma Dc_long (i : Fin 24) (h : ¬ i.1 < 12) : Dc i = ζ ^ (i.1 - 12) * (1 + ζ) := by
  simp only [Dc, Dvec, h, ite_false, toC_iterate]; simp [toC]

lemma Dvec_injective : Function.Injective Dvec := by decide +kernel

lemma Dc_injective : Function.Injective Dc := toC_injective.comp Dvec_injective

/-- Index of the opposite vector. -/
def negI (i : Fin 24) : Fin 24 :=
  if h : i.1 < 12 then ⟨(i.1 + 6) % 12, by omega⟩ else ⟨(i.1 - 12 + 6) % 12 + 12, by omega⟩

lemma Dvec_negI : ∀ i, Dvec (negI i) = -Dvec i := by decide +kernel
lemma negI_negI : ∀ i, negI (negI i) = i := by decide +kernel
lemma Dc_negI (i : Fin 24) : Dc (negI i) = -Dc i := by
  rw [Dc, Dvec_negI, toC_neg]; rfl

lemma normSq_one_add_ζ : ‖1 + ζ‖ ^ 2 = Q := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [ζ, Q]
  nlinarith [sqrt3_sq]

lemma norm_one_add_ζ : ‖1 + ζ‖ = q := by
  have := normSq_one_add_ζ
  rw [← q_sq] at this
  exact (pow_left_inj₀ (norm_nonneg _) q_pos.le (by norm_num)).1 this

lemma one_add_ζ_ne_zero : 1 + ζ ≠ 0 := by
  intro h
  have := norm_one_add_ζ
  rw [h, norm_zero] at this
  exact absurd this q_pos.ne

lemma norm_Dc_short (i : Fin 24) (h : i.1 < 12) : ‖Dc i‖ = 1 := by
  rw [Dc_short i h, norm_pow, norm_ζ, one_pow]
lemma norm_Dc_long (i : Fin 24) (h : ¬ i.1 < 12) : ‖Dc i‖ = q := by
  rw [Dc_long i h, norm_mul, norm_pow, norm_ζ, one_pow, one_mul, norm_one_add_ζ]

/-- The two circles `|k| = 1` and `|k| = q`. -/
def Kset : Set ℂ := {k | ‖k‖ = 1 ∨ ‖k‖ = q}

lemma q_gt_one : 1 < q := by
  have h : 1 < q ^ 2 := by rw [q_sq]; unfold Q; linarith [sqrt3_pos]
  nlinarith [q_pos]
lemma q_ne_one : q ≠ 1 := q_gt_one.ne'

lemma Dc_mem_K (i : Fin 24) : Dc i ∈ Kset := by
  by_cases h : i.1 < 12
  · exact Or.inl (norm_Dc_short i h)
  · exact Or.inr (norm_Dc_long i h)

lemma ne_zero_of_mem_K {k : ℂ} (h : k ∈ Kset) : k ≠ 0 := by
  rintro rfl
  rcases h with h | h <;> simp at h
  exact q_pos.ne h

lemma neg_mem_K {k : ℂ} (h : k ∈ Kset) : -k ∈ Kset := by
  simpa [Kset] using h

end Dodecagonal
