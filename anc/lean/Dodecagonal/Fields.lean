import Dodecagonal.Split

/-! # Stationary fields: definitions, and Theorem 1.1 for ergodic fields -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω]

/-- `μ` is the spectral measure of the field `φ(x) = f(x +ᵥ ω)`: a finite measure on the plane of
wave vectors with `𝔼 f(ω) f(x +ᵥ ω) = ∫ e^{ik·x} dμ(k)`. -/
structure IsSpectral (P : Measure Ω) (f : Ω → ℝ) (μ : Measure ℂ) : Prop where
  finite : IsFiniteMeasure μ
  corr : ∀ x : ℂ, charFun μ x = ((∫ ω, f ω * f (x +ᵥ ω) ∂P : ℝ) : ℂ)

/-- `L φ = 0`: the spectral measure is carried by the circles `|k| = 1` and `|k| = q`. -/
def SharpField (P : Measure Ω) (f : Ω → ℝ) : Prop := ∃ μ, IsSpectral P f μ ∧ μ Ksetᶜ = 0

/-- the energy `E_r(φ) = 𝔼[r φ² - φ³ + φ⁴]` -/
noncomputable def energyF (P : Measure Ω) (r : ℝ) (f : Ω → ℝ) : ℝ :=
  ∫ ω, (r * f ω ^ 2 - f ω ^ 3 + f ω ^ 4) ∂P

lemma IsSpectral.unique {P : Measure Ω} {f : Ω → ℝ} {μ ν : Measure ℂ} (h : IsSpectral P f μ)
    (h' : IsSpectral P f ν) : μ = ν := by
  have := h.finite
  have := h'.finite
  apply Measure.ext_of_charFun
  funext x
  rw [h.corr, h'.corr]

variable [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

lemma memLp_ofReal (hf : MemLp f 4 P) : MemLp (fun ω => (f ω : ℂ)) 4 P := hf.ofReal

/-- the field as an element of `L⁴` -/
noncomputable def toL4 (hf : MemLp f 4 P) : Lp ℂ 4 P := (memLp_ofReal hf).toLp _

lemma toL4_coe (hf : MemLp f 4 P) : toL4 hf =ᵐ[P] fun ω => (f ω : ℂ) := MemLp.coeFn_toLp _

lemma toL4_real (hf : MemLp f 4 P) : star (toL4 hf) = toL4 hf := by
  apply Lp.ext
  filter_upwards [star_coe (toL4 hf), toL4_coe hf] with ω h1 h2
  rw [h1, h2, conj_ofReal]

lemma toL4_corr (hf : MemLp f 4 P) (x : ℂ) :
    ⟪incl P (toL4 hf), (R2 P).U x (incl P (toL4 hf))⟫_ℂ = ((∫ ω, f ω * f (x +ᵥ ω) ∂P : ℝ) : ℂ) := by
  rw [inner2, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [incl_coe (toL4 hf), toL4_coe hf, R2_coe x (incl P (toL4 hf)),
    ae_shift P x (incl_coe (toL4 hf)), ae_shift P x (toL4_coe hf)] with ω h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, conj_ofReal]; push_cast; rfl

lemma isSpectral_specF (hf : MemLp f 4 P) : IsSpectral P f (specF (toL4 hf)) :=
  ⟨inferInstance, fun x => by rw [specF, Rep.charFun_spec, toL4_corr]⟩

/-- Every stationary field in `L⁴` has a spectral measure, and only one. -/
theorem existsUnique_spectral (hf : MemLp f 4 P) : ∃! μ, IsSpectral P f μ :=
  ⟨_, isSpectral_specF hf, fun _ h => h.unique (isSpectral_specF hf)⟩

lemma sharp_iff (hf : MemLp f 4 P) : SharpField P f ↔ ∀ᵐ k ∂(specF (toL4 hf)), k ∈ Kset := by
  constructor
  · rintro ⟨μ, h1, h2⟩
    rw [← h1.unique (isSpectral_specF hf)]; exact h2
  · intro h; exact ⟨_, isSpectral_specF hf, h⟩

/-! ### Moments -/

lemma int4 (hf : MemLp f 4 P) : Integrable (fun ω => f ω ^ 4) P := by
  have := hf.integrable_norm_pow (p := 4) (by norm_num)
  refine this.congr (Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs]
  exact Even.pow_abs (by decide) _

lemma memLp_mono {p : ℝ≥0∞} (hp : p ≤ 4) (hf : MemLp f 4 P) : MemLp f p P := hf.mono_exponent hp

lemma int2 (hf : MemLp f 4 P) : Integrable (fun ω => f ω ^ 2) P := by
  have := (memLp_mono (p := 2) (by norm_num) hf).integrable_norm_pow (p := 2) (by norm_num)
  refine this.congr (Eventually.of_forall fun ω => ?_)
  simp

lemma int3 (hf : MemLp f 4 P) : Integrable (fun ω => f ω ^ 3) P := by
  have h3 : MemLp f 3 P := memLp_mono (by norm_num) hf
  have := h3.integrable_norm_pow (p := 3) (by norm_num)
  refine this.mono (h3.aestronglyMeasurable.pow 3) (Eventually.of_forall fun ω => ?_)
  simp

lemma m2_eq (hf : MemLp f 4 P) : ‖incl P (toL4 hf)‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  rw [norm2_sq]
  refine integral_congr_ae ?_
  filter_upwards [toL4_coe hf] with ω h
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma m4_eq (hf : MemLp f 4 P) : ‖toL4 hf‖ ^ 4 = ∫ ω, f ω ^ 4 ∂P := by
  rw [norm4_pow]
  refine integral_congr_ae ?_
  filter_upwards [toL4_coe hf] with ω h
  rw [h, Complex.norm_real, Real.norm_eq_abs]; exact Even.pow_abs (by decide) _

lemma m3_eq (hf : MemLp f 4 P) :
    (⟪incl P (toL4 hf), mul4 P (toL4 hf) (toL4 hf)⟫_ℂ).re = ∫ ω, f ω ^ 3 ∂P := by
  have : ⟪incl P (toL4 hf), mul4 P (toL4 hf) (toL4 hf)⟫_ℂ = ((∫ ω, f ω ^ 3 ∂P : ℝ) : ℂ) := by
    rw [inner2, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [incl_coe (toL4 hf), toL4_coe hf, mul4_coe (toL4 hf) (toL4 hf)] with ω h1 h2 h3
    rw [h1, h3, h2, conj_ofReal]; push_cast; ring
  rw [this, ofReal_re]

lemma energyF_eq (hf : MemLp f 4 P) (r : ℝ) : energyF P r f
    = r * ∫ ω, f ω ^ 2 ∂P - ∫ ω, f ω ^ 3 ∂P + ∫ ω, f ω ^ 4 ∂P := by
  have h1 : ∫ ω, (r * f ω ^ 2 - f ω ^ 3 + f ω ^ 4) ∂P
      = ∫ ω, (r * f ω ^ 2 - f ω ^ 3) ∂P + ∫ ω, f ω ^ 4 ∂P :=
    integral_add (((int2 hf).const_mul r).sub (int3 hf)) (int4 hf)
  have h2 : ∫ ω, (r * f ω ^ 2 - f ω ^ 3) ∂P = ∫ ω, r * f ω ^ 2 ∂P - ∫ ω, f ω ^ 3 ∂P :=
    integral_sub ((int2 hf).const_mul r) (int3 hf)
  rw [energyF, h1, h2, integral_const_mul]

section ergodic
variable [ErgodicVAdd ℂ Ω P]

/-- The star bounds for a sharp ergodic field. -/
theorem field_starBound (hf : MemLp f 4 P) (hs : SharpField P f) :
    ∀ᵐ ω ∂P, IsAmp (toL4 hf) (ampl (toL4 hf) ω) ∧ StarBound (ampl (toL4 hf) ω) (∫ ω, f ω ^ 2 ∂P)
      (∫ ω, f ω ^ 3 ∂P) (∫ ω, f ω ^ 4 ∂P) := by
  obtain ⟨g, hg⟩ := exists_kfield (toL4_real hf) ((sharp_iff hf).1 hs)
  filter_upwards [ae_isAmp (toL4 hf)] with ω hω
  refine ⟨hω, ?_⟩
  have := hg.starBound hω
  rwa [m2_eq, m3_eq, m4_eq] at this

/-- **Theorem 1.1 (a), (b), (c), lower bounds, ergodic fields.** -/
theorem ergodic_lower (hf : MemLp f 4 P) (hs : SharpField P f) {t : ℝ} (h4 : 4 / 141 < t)
    (h5 : t ≤ 5 / 141) : eOf t ≤ energyF P (rOf t) f := by
  obtain ⟨ω, _, h⟩ := (field_starBound hf hs).exists
  rw [energyF_eq hf]; exact (h.case_a h4 h5).1

theorem ergodic_lower_c (hf : MemLp f 4 P) (hs : SharpField P f) (r : ℝ) :
    (r - 16 / 141) * ∫ ω, f ω ^ 2 ∂P ≤ energyF P r f := by
  obtain ⟨ω, _, h⟩ := (field_starBound hf hs).exists
  rw [energyF_eq hf]; exact h.case_c r

end ergodic
end Dodecagonal
