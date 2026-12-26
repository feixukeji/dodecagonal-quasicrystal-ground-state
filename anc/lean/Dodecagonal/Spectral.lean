import Mathlib

/-!
# Unitary representations of the plane and their spectral measures

`Rep X` is a strongly continuous isometric representation of the translations of the plane `ℂ = ℝ²`
on a complex Banach space. For a Hilbert space we construct the spectral measure of a vector
(Bochner's theorem): `⟪f, U_x f⟫ = ∫ e^{i k·x} dμ_f(k)`.
-/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Real
open scoped ENNReal InnerProductSpace FourierTransform

/-- Strongly continuous isometric representation of the plane. -/
structure Rep (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- the operators -/
  U : ℂ → X →ₗᵢ[ℂ] X
  zero' : ∀ f, U 0 f = f
  add' : ∀ x y f, U (x + y) f = U x (U y f)
  cont' : ∀ f, Continuous fun x => U x f

namespace Rep
section basic
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (R : Rep X)

lemma inner_U (x y : ℂ) (f : X) : ⟪R.U x f, R.U y f⟫_ℂ = ⟪f, R.U (y - x) f⟫_ℂ := by
  have : R.U y f = R.U x (R.U (y - x) f) := by rw [← R.add']; congr 2; ring
  rw [this, LinearIsometry.inner_map_map]

/-- The correlation function `x ↦ ⟪f, U_x f⟫`. -/
noncomputable def corr (f : X) (x : ℂ) : ℂ := ⟪f, R.U x f⟫_ℂ

lemma corr_continuous (f : X) : Continuous (R.corr f) := continuous_const.inner (R.cont' f)

lemma corr_zero (f : X) : R.corr f 0 = (‖f‖ : ℂ) ^ 2 := by
  rw [corr, R.zero', inner_self_eq_norm_sq_to_K]; simp

lemma corr_norm_le (f : X) (x : ℂ) : ‖R.corr f x‖ ≤ ‖f‖ ^ 2 := by
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [LinearIsometry.norm_map, sq]

end basic

/-! ### Bochner's theorem -/
section bochner

lemma gauss_integrable {ε : ℝ} (hε : 0 < ε) : Integrable fun z : ℂ => Real.exp (-ε * ‖z‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (ε:ℂ))
    (by simpa using hε) 0 0).norm
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  rw [← ofReal_neg, ← ofReal_pow, ← ofReal_mul, ofReal_re]

lemma gauss_integral {ε : ℝ} (hε : 0 < ε) : ∫ z : ℂ, Real.exp (-ε * ‖z‖ ^ 2) = π / ε := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) hε
  rw [h, Complex.finrank_real_complex]; norm_num

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)

/-- The truncated correlation function. -/
noncomputable def trunc (f : X) (ε : ℝ) (z : ℂ) : ℂ := Real.exp (-ε * ‖z‖ ^ 2) • R.corr f z

lemma trunc_continuous (f : X) (ε : ℝ) : Continuous (R.trunc f ε) := by
  have := R.corr_continuous f
  unfold trunc; fun_prop

lemma trunc_norm_le (f : X) {ε : ℝ} (z : ℂ) :
    ‖R.trunc f ε z‖ ≤ Real.exp (-ε * ‖z‖ ^ 2) * ‖f‖ ^ 2 := by
  rw [trunc, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (R.corr_norm_le f z) (Real.exp_pos _).le

lemma trunc_norm_le' (f : X) {ε : ℝ} (hε : 0 < ε) (z : ℂ) : ‖R.trunc f ε z‖ ≤ ‖f‖ ^ 2 := by
  refine (R.trunc_norm_le f z).trans ?_
  have : Real.exp (-ε * ‖z‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖z‖]
  nlinarith [sq_nonneg ‖f‖]

lemma trunc_integrable (f : X) {ε : ℝ} (hε : 0 < ε) : Integrable (R.trunc f ε) :=
  ((gauss_integrable hε).mul_const (‖f‖ ^ 2)).mono' (R.trunc_continuous f ε).aestronglyMeasurable
    (Eventually.of_forall fun z => R.trunc_norm_le f z)

/-- Positivity: the Fourier transform of the truncated correlation function is nonnegative. -/
lemma fourier_trunc_nonneg (f : X) {ε : ℝ} (hε : 0 < ε) (ξ : ℂ) :
    ∃ p : ℝ, 0 ≤ p ∧ 𝓕 (R.trunc f ε) ξ = p := by
  let γ : ℂ → ℝ := fun y => Real.exp (-(2 * ε) * ‖y‖ ^ 2)
  let χ : ℂ → ℂ := fun y => cexp (↑(-2 * π * ⟪y, ξ⟫_ℝ) * I)
  have hχ : ∀ x y, χ (y - x) = (starRingEnd ℂ) (χ x) * χ y := by
    intro x y
    simp only [χ]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    rw [inner_sub_left]
    simp only [map_mul, conj_I, conj_ofReal]
    push_cast; ring
  have hχc : Continuous χ := by simp only [χ]; fun_prop
  have hχn : ∀ y, ‖χ y‖ = 1 := fun y => Complex.norm_exp_ofReal_mul_I _
  have hγ : Integrable γ := gauss_integrable (by positivity)
  have hγc : Continuous γ := by simp only [γ]; fun_prop
  let g : ℂ → X := fun y => ((γ y : ℂ) * χ y) • R.U y f
  have hgc : Continuous g := by
    have := R.cont' f
    simp only [g]; fun_prop
  have hg : Integrable g := by
    refine (hγ.mul_const ‖f‖).mono' hgc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    simp only [g]
    rw [norm_smul, norm_mul, hχn, LinearIsometry.norm_map, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_one]
  let T := ∫ y, g y
  let h : ℂ → ℂ := fun z => χ z * R.corr f z
  have hhc : Continuous h := hχc.mul (R.corr_continuous f)
  have hhn : ∀ z, ‖h z‖ ≤ ‖f‖ ^ 2 := fun z => by
    simp only [h]; rw [norm_mul, hχn, one_mul]; exact R.corr_norm_le f z
  have e1 : ⟪T, T⟫_ℂ = ∫ x, ∫ z, ((γ x * γ (x + z) : ℝ) : ℂ) * h z := by
    have : ⟪T, T⟫_ℂ = ∫ x, ⟪g x, T⟫_ℂ := by
      rw [← inner_conj_symm, ← integral_inner hg, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact inner_conj_symm _ _
    rw [this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_inner hg, ← integral_add_left_eq_self _ x]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [g, h]
    rw [inner_smul_left, inner_smul_right, R.inner_U]
    have : χ z = (starRingEnd ℂ) (χ x) * χ (x + z) := by rw [← hχ]; congr 1; ring
    rw [this, map_mul, conj_ofReal, add_sub_cancel_left]
    simp only [corr]; push_cast; ring
  have e2 : ∀ z, ∫ x, γ x * γ (x + z) = π / (4 * ε) * Real.exp (-ε * ‖z‖ ^ 2) := by
    intro z
    have : ∀ x, γ x * γ (x + z) = Real.exp (-(4 * ε) * ‖x + z / 2‖ ^ 2) * Real.exp (-ε * ‖z‖ ^ 2) := by
      intro x
      simp only [γ]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have n1 : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [n1, n1, n1, n1]
      have h1 : (z / 2).re = z.re / 2 := by simp
      have h2 : (z / 2).im = z.im / 2 := by simp
      simp only [add_re, add_im, h1, h2]; ring
    simp only [this]
    rw [integral_mul_const, integral_add_right_eq_self (fun x => Real.exp (-(4 * ε) * ‖x‖ ^ 2)),
      gauss_integral (by positivity)]
  have e3 : ⟪T, T⟫_ℂ = ((π / (4 * ε) : ℝ) : ℂ) * 𝓕 (R.trunc f ε) ξ := by
    rw [e1, integral_integral_swap]
    · have : ∀ z, ∫ x, ((γ x * γ (x + z) : ℝ) : ℂ) * h z
          = ((π / (4 * ε) : ℝ) : ℂ) * (cexp (↑(-2 * π * ⟪z, ξ⟫_ℝ) * I) • R.trunc f ε z) := by
        intro z
        have h0 : ∫ x, ((γ x * γ (x + z) : ℝ) : ℂ) = ((∫ x, γ x * γ (x + z) : ℝ) : ℂ) :=
          integral_ofReal
        rw [integral_mul_const, h0, e2]
        simp only [h, χ, trunc, smul_eq_mul, real_smul]
        push_cast; ring
      simp only [this]
      rw [integral_const_mul, Real.fourier_eq']
    · have h1 : Integrable (fun q : ℂ × ℂ => γ q.1 * γ (q.1 + q.2)) (volume.prod volume) := by
        have h2 : Integrable (fun q : ℂ × ℂ => γ q.1 * γ q.2) (volume.prod volume) := hγ.mul_prod hγ
        exact (measurePreserving_prod_add volume volume).integrable_comp_of_integrable h2
      refine (h1.mul_const (‖f‖ ^ 2)).mono' ?_ (Eventually.of_forall fun q => ?_)
      · apply Continuous.aestronglyMeasurable
        show Continuous fun q : ℂ × ℂ => ((γ q.1 * γ (q.1 + q.2) : ℝ) : ℂ) * h q.2
        fun_prop
      · simp only [Function.uncurry]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (hhn _) (by positivity)
  refine ⟨‖T‖ ^ 2 / (π / (4 * ε)), by positivity, ?_⟩
  rw [inner_self_eq_norm_sq_to_K] at e3
  have hp : ((π / (4 * ε) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, ofReal_eq_zero]; positivity
  rw [ofReal_div, eq_div_iff hp, mul_comm, ← e3]
  simp

/-- The density of the approximate spectral measure. -/
noncomputable def dens (f : X) (ε : ℝ) (ξ : ℂ) : ℝ := (𝓕 (R.trunc f ε) ξ).re

lemma dens_nonneg (f : X) {ε : ℝ} (hε : 0 < ε) (ξ : ℂ) : 0 ≤ R.dens f ε ξ := by
  obtain ⟨p, hp, e⟩ := R.fourier_trunc_nonneg f hε ξ
  rw [dens, e]; simpa using hp

lemma dens_coe (f : X) {ε : ℝ} (hε : 0 < ε) (ξ : ℂ) : (R.dens f ε ξ : ℂ) = 𝓕 (R.trunc f ε) ξ := by
  obtain ⟨p, hp, e⟩ := R.fourier_trunc_nonneg f hε ξ
  rw [dens, e]; simp

lemma dens_continuous (f : X) {ε : ℝ} (hε : 0 < ε) : Continuous (R.dens f ε) := by
  have h : Continuous (𝓕 (R.trunc f ε)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (R.trunc_integrable f hε)
  exact Complex.continuous_re.comp h

/-- The total mass, tested against a Gaussian. -/
lemma dens_gauss_le (f : X) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∫ ξ, R.dens f ε ξ * Real.exp (-δ * ‖ξ‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  have hF := R.trunc_integrable f hε
  let G : ℂ → ℂ := fun ξ => cexp (-(δ : ℂ) * ‖ξ‖ ^ 2)
  have hG0 : ∀ ξ, G ξ = (Real.exp (-δ * ‖ξ‖ ^ 2) : ℝ) := fun ξ => by simp [G]
  have hG : Integrable G := by
    have := (gauss_integrable hδ).ofReal (𝕜 := ℂ)
    exact this.congr (Eventually.of_forall fun ξ => (hG0 ξ).symm)
  have flip := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (L := innerₗ ℂ) Real.continuous_fourierChar continuous_inner hF hG
  have hflip : (innerₗ ℂ).flip = innerₗ ℂ := by
    ext x <;> simp [real_inner_comm]
  rw [hflip] at flip
  have e1 : ((∫ ξ, R.dens f ε ξ * Real.exp (-δ * ‖ξ‖ ^ 2) : ℝ) : ℂ)
      = ∫ z, R.trunc f ε z • 𝓕 G z := by
    rw [← integral_complex_ofReal]
    refine Eq.trans ?_ flip
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [ofReal_mul]
    rw [R.dens_coe f hε, hG0]; rfl
  have e2 : ∀ z, 𝓕 G z = ((π / δ * Real.exp (-(π ^ 2 / δ) * ‖z‖ ^ 2) : ℝ) : ℂ) := by
    intro z
    have := fourier_gaussian_innerProductSpace (V := ℂ) (b := (δ:ℂ)) (by simpa using hδ) z
    simp only [G]
    rw [this, Complex.finrank_real_complex]
    push_cast
    norm_num
    left; congr 1; ring
  have hb := norm_integral_le_of_norm_le (μ := volume) (f := fun z => R.trunc f ε z • 𝓕 G z)
    (((gauss_integrable (ε := π ^ 2 / δ) (by positivity)).const_mul (π / δ)).const_mul (‖f‖ ^ 2))
    (Eventually.of_forall fun z => by
      rw [norm_smul, e2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (R.trunc_norm_le' f hε z) (by positivity))
  rw [← e1, Complex.norm_real, Real.norm_eq_abs, integral_const_mul, integral_const_mul,
    gauss_integral (by positivity)] at hb
  refine (le_abs_self _).trans (hb.trans_eq ?_)
  have := Real.pi_pos.ne'
  field_simp

lemma dens_integrable (f : X) {ε : ℝ} (hε : 0 < ε) : Integrable (R.dens f ε) := by
  have hc := R.dens_continuous f hε
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (R.dens_nonneg f hε))]
  let φ : ℕ → ℂ → ℝ≥0∞ := fun n ξ =>
    ENNReal.ofReal (R.dens f ε ξ * Real.exp (-(1 / ((n:ℝ) + 1)) * ‖ξ‖ ^ 2))
  have hφm : ∀ n, Measurable (φ n) := fun n => by
    apply Continuous.measurable; simp only [φ]
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim : ∀ ξ, Tendsto (fun n => φ n ξ) atTop (𝓝 (ENNReal.ofReal (R.dens f ε ξ))) := by
    intro ξ
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h1 : Tendsto (fun n : ℕ => -(1 / ((n:ℝ) + 1)) * ‖ξ‖ ^ 2) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.mul_const (‖ξ‖ ^ 2)
      simpa using this
    have := ((Real.continuous_exp.tendsto 0).comp h1).const_mul (R.dens f ε ξ)
    simpa using this
  have hle : ∀ n, ∫⁻ ξ, φ n ξ ≤ ENNReal.ofReal (‖f‖ ^ 2) := by
    intro n
    have hδ : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    have hint : Integrable fun ξ => R.dens f ε ξ * Real.exp (-(1 / ((n:ℝ) + 1)) * ‖ξ‖ ^ 2) := by
      refine (gauss_integrable hδ).bdd_mul (c := ∫ z, ‖R.trunc f ε z‖) hc.aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [← Complex.norm_real, R.dens_coe f hε, Real.fourier_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ξ =>
      mul_nonneg (R.dens_nonneg f hε ξ) (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (R.dens_gauss_le f hε hδ)
  calc ∫⁻ ξ, ENNReal.ofReal (R.dens f ε ξ) = ∫⁻ ξ, liminf (fun n => φ n ξ) atTop :=
        lintegral_congr fun ξ => (hlim ξ).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ξ, φ n ξ) atTop := lintegral_liminf_le hφm
    _ ≤ ENNReal.ofReal (‖f‖ ^ 2) := by
        refine liminf_le_of_le ?_ ?_
        · isBoundedDefault
        · intro b hb
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans (hle n)
    _ < ∞ := ENNReal.ofReal_lt_top

/-- The approximate spectral measure. -/
noncomputable def approx (f : X) (ε : ℝ) : Measure ℂ :=
  (volume.withDensity fun ξ => ENNReal.ofReal (R.dens f ε ξ)).map fun ξ => (2 * π) • ξ

lemma charFun_approx (f : X) {ε : ℝ} (hε : 0 < ε) (x : ℂ) :
    charFun (R.approx f ε) x = R.trunc f ε x := by
  have hc := R.dens_continuous f hε
  rw [charFun_apply, approx, integral_map (by fun_prop) (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have inv := (R.trunc_continuous f ε).fourierInv_fourier_eq (R.trunc_integrable f hε)
    (by
      have := (R.dens_integrable f hε).ofReal (𝕜 := ℂ)
      exact this.congr (Eventually.of_forall fun ξ => R.dens_coe f hε ξ))
  have := congrFun inv x
  rw [← this, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [ENNReal.toReal_ofReal (R.dens_nonneg f hε ξ)]
  rw [← R.dens_coe f hε, real_smul, smul_eq_mul, mul_comm, inner_smul_left]
  simp

lemma trunc_tendsto (f : X) (x : ℂ) :
    Tendsto (fun n : ℕ => R.trunc f (1 / ((n:ℝ) + 1)) x) atTop (𝓝 (R.corr f x)) := by
  have h1 : Tendsto (fun n : ℕ => -(1 / ((n:ℝ) + 1)) * ‖x‖ ^ 2) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.mul_const (‖x‖ ^ 2)
    simpa using this
  have h2 := ((Real.continuous_exp.tendsto 0).comp h1).smul_const (R.corr f x)
  rw [Real.exp_zero, one_smul] at h2
  exact h2

lemma approx_prob (f : X) (hf : ‖f‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (R.approx f ε) := by
  have h0 := R.charFun_approx f hε 0
  have hfin : IsFiniteMeasure (volume.withDensity fun ξ => ENNReal.ofReal (R.dens f ε ξ)) :=
    isFiniteMeasure_withDensity_ofReal (R.dens_integrable f hε).2
  have hfin2 : IsFiniteMeasure (R.approx f ε) := by unfold approx; infer_instance
  rw [charFun_zero] at h0
  simp only [trunc, R.corr_zero, hf] at h0
  norm_num at h0
  refine ⟨?_⟩
  have h1 : (R.approx f ε).real Set.univ = 1 := by exact_mod_cast h0
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h1
  exact h1

/-- A continuous limit of characteristic functions of probability measures is a characteristic
function. -/
lemma exists_of_charFun_tendsto (ν : ℕ → ProbabilityMeasure ℂ) {c : ℂ → ℂ} (hc : Continuous c)
    (hlim : ∀ x, Tendsto (fun n => charFun (ν n : Measure ℂ) x) atTop (𝓝 (c x))) :
    ∃ μ : ProbabilityMeasure ℂ, ∀ x, charFun (μ : Measure ℂ) x = c x := by
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure ℂ) : Measure ℂ) | μ ∈ Set.range ν} := by
    have := isTightMeasureSet_of_tendsto_charFun (μ := fun n => (ν n : Measure ℂ))
      hc.continuousAt hlim
    have e : {((μ : ProbabilityMeasure ℂ) : Measure ℂ) | μ ∈ Set.range ν}
        = Set.range fun n => (ν n : Measure ℂ) := by
      apply Set.eq_of_subset_of_subset
      · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
      · rintro _ ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [e]; exact this
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨μ₀, -, hμ₀⟩ := hcomp.ultrafilter_le_nhds ((hyperfilter ℕ).map ν)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact univ_mem' fun n => subset_closure ⟨n, rfl⟩)
  have hμ : Tendsto ν (hyperfilter ℕ) (𝓝 μ₀) := hμ₀
  refine ⟨μ₀, fun x => ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hμ
  have h1 := hμ (BoundedContinuousFunction.innerProbChar x)
  simp_rw [← charFun_eq_integral_innerProbChar] at h1
  exact tendsto_nhds_unique h1 ((hlim x).mono_left Nat.hyperfilter_le_atTop)

lemma exists_spectral_unit (f : X) (hf : ‖f‖ = 1) :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ ∀ x, charFun μ x = ⟪f, R.U x f⟫_ℂ := by
  have hε : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  obtain ⟨μ, h⟩ := exists_of_charFun_tendsto
    (fun n : ℕ => (⟨R.approx f (1 / ((n:ℝ) + 1)), R.approx_prob f hf (hε n)⟩ : ProbabilityMeasure ℂ))
    (R.corr_continuous f) (fun x => by
      refine (R.trunc_tendsto f x).congr fun n => ?_
      exact (R.charFun_approx f (hε n) x).symm)
  exact ⟨μ, inferInstance, h⟩

/-- **Bochner's theorem**: the spectral measure of a vector. -/
theorem exists_spectral (f : X) :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ ∀ x, charFun μ x = ⟪f, R.U x f⟫_ℂ := by
  by_cases h0 : f = 0
  · exact ⟨0, inferInstance, fun x => by simp [h0]⟩
  · have hn : ‖f‖ ≠ 0 := norm_ne_zero_iff.2 h0
    obtain ⟨μ, h1, h2⟩ := R.exists_spectral_unit (((‖f‖⁻¹ : ℝ) : ℂ) • f) (by
      rw [norm_smul]; simp [hn])
    refine ⟨(‖f‖₊ ^ 2) • μ, inferInstance, fun x => ?_⟩
    rw [charFun_apply, integral_smul_nnreal_measure, ← charFun_apply, h2]
    simp only [map_smul, inner_smul_left, inner_smul_right]
    have : (‖f‖ : ℂ) ≠ 0 := by simpa using hn
    rw [NNReal.smul_def, conj_ofReal]
    simp only [NNReal.coe_pow, coe_nnnorm, real_smul, ofReal_pow, ofReal_inv]
    field_simp

/-- The spectral measure of a vector. -/
noncomputable def spec (f : X) : Measure ℂ := (R.exists_spectral f).choose
instance (f : X) : IsFiniteMeasure (R.spec f) := (R.exists_spectral f).choose_spec.1
lemma charFun_spec (f : X) (x : ℂ) : charFun (R.spec f) x = ⟪f, R.U x f⟫_ℂ :=
  (R.exists_spectral f).choose_spec.2 x

lemma spec_univ (f : X) : (R.spec f).real Set.univ = ‖f‖ ^ 2 := by
  have h := R.charFun_spec f 0
  rw [charFun_zero, R.zero', inner_self_eq_norm_sq_to_K] at h
  have h' : (((R.spec f).real Set.univ : ℝ) : ℂ) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by rw [h]; simp
  exact_mod_cast h'

end bochner

end Rep
end Dodecagonal
