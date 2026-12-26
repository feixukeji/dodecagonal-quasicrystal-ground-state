import Dodecagonal.Decomp

/-! # The kernel with symbol `(1 + |k|²)⁻²` -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex Set
open scoped ENNReal InnerProductSpace

lemma expw_integrable {c : ℝ} (hc : 0 < c) : Integrable fun x : ℂ => Real.exp (-(c * ‖x‖)) := by
  have h1 : Integrable (fun x : ℂ => (1 + ‖x‖) ^ (-(3 : ℝ))) volume :=
    integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)
  refine (h1.const_mul (6 / c ^ 3 * Real.exp c)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hx : 0 < 1 + ‖x‖ := by positivity
  have h2 := Real.pow_div_factorial_le_exp (c * (1 + ‖x‖)) (by positivity) 3
  have h3 : ((3).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h2
  rw [Real.rpow_neg hx.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h4 : Real.exp (-(c * ‖x‖)) = Real.exp c / Real.exp (c * (1 + ‖x‖)) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [h4, div_le_iff₀ (Real.exp_pos _)]
  have h5 : 0 < 6 / c ^ 3 * Real.exp c * ((1 + ‖x‖) ^ 3)⁻¹ := by positivity
  calc Real.exp c = 6 / c ^ 3 * Real.exp c * ((1 + ‖x‖) ^ 3)⁻¹ * ((c * (1 + ‖x‖)) ^ 3 / 6) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 h5.le

/-- the integrand -/
noncomputable def kint (x : ℂ) (t : ℝ) : ℝ := (4 * Real.pi)⁻¹ * Real.exp (-t - ‖x‖ ^ 2 / (4 * t))

/-- The kernel with Fourier transform `(1 + |k|²)⁻²`. -/
noncomputable def Kr (x : ℂ) : ℝ := ∫ t in Ioi (0 : ℝ), kint x t

lemma kint_nonneg (x : ℂ) (t : ℝ) : 0 ≤ kint x t := by unfold kint; positivity

lemma kint_le (x : ℂ) {t : ℝ} (ht : 0 < t) :
    kint x t ≤ (4 * Real.pi)⁻¹ * Real.exp (-(1 / 2 * ‖x‖)) * Real.exp (-(1 / 2 * t)) := by
  rw [kint, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h : -(1 / 2 * ‖x‖) + -(1 / 2 * t) - (-t - ‖x‖ ^ 2 / (4 * t)) = (t ^ 2 + (t - ‖x‖) ^ 2) / (4 * t) := by
    field_simp; ring
  have h2 : 0 ≤ (t ^ 2 + (t - ‖x‖) ^ 2) / (4 * t) := by positivity
  linarith

lemma exp_int : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 2 * t))) (Ioi 0) := by
  have := integrableOn_exp_mul_Ioi (a := -(1/2)) (by norm_num) 0
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only; congr 1; ring

lemma exp_int_val : ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2 * t)) = 2 := by
  have := integral_exp_mul_Ioi (a := -(1/2)) (by norm_num) 0
  rw [mul_zero, Real.exp_zero] at this
  have e : (-1 : ℝ) / -(1 / 2) = 2 := by norm_num
  rw [e] at this
  refine Eq.trans ?_ this
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  congr 1; ring

lemma kint_meas : Measurable fun z : ℂ × ℝ => kint z.1 z.2 := by unfold kint; fun_prop

lemma kint_integrable (x : ℂ) : IntegrableOn (kint x) (Ioi 0) := by
  refine (exp_int.const_mul ((4 * Real.pi)⁻¹ * Real.exp (-(1 / 2 * ‖x‖)))).mono'
    (kint_meas.comp measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (kint_nonneg x t)]; exact kint_le x ht

lemma Kr_nonneg (x : ℂ) : 0 ≤ Kr x := integral_nonneg fun t => kint_nonneg x t

lemma Kr_le (x : ℂ) : Kr x ≤ Real.exp (-(1 / 2 * ‖x‖)) := by
  have h1 : Kr x ≤ ∫ t in Ioi (0 : ℝ), (4 * Real.pi)⁻¹ * Real.exp (-(1 / 2 * ‖x‖)) * Real.exp (-(1 / 2 * t)) :=
    setIntegral_mono_on (kint_integrable x) (exp_int.const_mul _) measurableSet_Ioi fun t ht => kint_le x ht
  rw [integral_const_mul, exp_int_val] at h1
  refine h1.trans ?_
  have h2 : (4 * Real.pi)⁻¹ * 2 ≤ 1 := by
    have := Real.pi_gt_three
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have h3 := (Real.exp_pos (-(1 / 2 * ‖x‖))).le
  nlinarith

lemma Kr_continuous : Continuous Kr := by
  refine continuous_of_dominated (F := kint) (bound := fun t => (4 * Real.pi)⁻¹ * Real.exp (-(1 / 2 * t)))
    (fun x => (kint_integrable x).1) (fun x => ?_) (exp_int.const_mul _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (kint_nonneg x t)]
    refine (kint_le x ht).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by simp))
  · refine Eventually.of_forall fun t => ?_
    unfold kint; fun_prop

lemma Kr_integrable : Integrable Kr :=
  (expw_integrable (c := 1 / 2) (by norm_num)).mono' Kr_continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (Kr_nonneg x)]; exact Kr_le x)

lemma Kr_neg (x : ℂ) : Kr (-x) = Kr x := by simp [Kr, kint]

lemma gauss_ft {t : ℝ} (ht : 0 < t) (k : ℂ) :
    ∫ x : ℂ, (kint x t : ℂ) * cexp ((⟪k, x⟫_ℝ : ℂ) * I) = ((t * Real.exp (-((1 + ‖k‖ ^ 2) * t)) : ℝ) : ℂ) := by
  have hb : 0 < (((4 * t)⁻¹ : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb I k
  have h2 : ∀ x : ℂ, (kint x t : ℂ) * cexp ((⟪k, x⟫_ℝ : ℂ) * I)
      = (((4 * Real.pi)⁻¹ * Real.exp (-t) : ℝ) : ℂ) * cexp (-(((4 * t)⁻¹ : ℝ) : ℂ) * ‖x‖ ^ 2 + I * (⟪k, x⟫_ℝ : ℂ)) := by
    intro x
    rw [kint, sub_eq_add_neg, Real.exp_add, Complex.exp_add]
    push_cast
    have : (-(4 * (t : ℂ))⁻¹ * (‖x‖ : ℂ) ^ 2) = -((‖x‖ : ℂ) ^ 2 / (4 * t)) := by field_simp
    rw [this, mul_comm I]; ring
  simp only [h2]
  rw [integral_const_mul, h1, Complex.finrank_real_complex]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : ((2 : ℕ) : ℂ) / 2 = 1 := by norm_num
  rw [e1, Complex.cpow_one]
  have e2 : I ^ 2 * (‖k‖ : ℂ) ^ 2 / (4 * (((4 * t)⁻¹ : ℝ) : ℂ)) = ((-(‖k‖ ^ 2 * t) : ℝ) : ℂ) := by
    rw [I_sq]; push_cast; field_simp
  rw [e2]
  have e3 : Real.exp (-((1 + ‖k‖ ^ 2) * t)) = Real.exp (-t) * Real.exp (-(‖k‖ ^ 2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e3]; push_cast; field_simp

/-- the Fourier transform of the kernel -/
theorem Kr_ft (k : ℂ) : Rep.ft volume (fun y => (Kr y : ℂ)) k = (((1 + ‖k‖ ^ 2) ^ 2)⁻¹ : ℝ) := by
  have hpos : 0 < 1 + ‖k‖ ^ 2 := by positivity
  have hprod : Integrable (fun z : ℂ × ℝ => (kint z.1 z.2 : ℂ) * cexp ((⟪k, z.1⟫_ℝ : ℂ) * I))
      (volume.prod (volume.restrict (Ioi 0))) := by
    have hb := ((expw_integrable (c := 1 / 2) (by norm_num)).const_mul (4 * Real.pi)⁻¹).mul_prod exp_int
    refine hb.mono' ?_ ?_
    · refine AEStronglyMeasurable.mul (Complex.measurable_ofReal.comp kint_meas).aestronglyMeasurable ?_
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · have : ∀ᵐ z ∂((volume : Measure ℂ).prod (volume.restrict (Ioi (0:ℝ)))), z.2 ∈ Ioi (0:ℝ) := by
        have := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℂ)) (ν := volume.restrict (Ioi (0:ℝ)))).ae
          (ae_restrict_mem measurableSet_Ioi)
        exact this
      filter_upwards [this] with z hz
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (kint_nonneg _ _)]
      exact kint_le _ hz
  have h1 : Rep.ft volume (fun y => (Kr y : ℂ)) k
      = ∫ x : ℂ, ∫ t in Ioi (0:ℝ), (kint x t : ℂ) * cexp ((⟪k, x⟫_ℝ : ℂ) * I) := by
    rw [Rep.ft]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [integral_mul_const, Kr]
    congr 1
    exact integral_complex_ofReal.symm
  rw [h1, integral_integral_swap hprod]
  have h2 : ∫ t in Ioi (0:ℝ), ∫ x : ℂ, (kint x t : ℂ) * cexp ((⟪k, x⟫_ℝ : ℂ) * I)
      = ∫ t in Ioi (0:ℝ), ((t * Real.exp (-((1 + ‖k‖ ^ 2) * t)) : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => gauss_ft ht k
  rw [h2, integral_complex_ofReal]
  congr 1
  have h3 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1 + ‖k‖ ^ 2) (by norm_num) hpos
  have h4 : ∫ t in Ioi (0:ℝ), t * Real.exp (-((1 + ‖k‖ ^ 2) * t))
      = ∫ t in Ioi (0:ℝ), t ^ ((2:ℝ) - 1) * Real.exp (-((1 + ‖k‖ ^ 2) * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  rw [h4, h3, Real.Gamma_two, mul_one, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [one_div, inv_pow]

end Dodecagonal
