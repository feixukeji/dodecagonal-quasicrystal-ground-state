import Dodecagonal.Main
import Dodecagonal.QCEq

/-! # The energy with a finite penalty -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

/-- the symbol `L(k)² = (1 - |k|²)² (q² - |k|²)²` -/
noncomputable def Wsym (k : ℂ) : ℝ := (1 - ‖k‖ ^ 2) ^ 2 * (Q - ‖k‖ ^ 2) ^ 2

lemma Wsym_nonneg (k : ℂ) : 0 ≤ Wsym k := by unfold Wsym; positivity
lemma Wsym_continuous : Continuous Wsym := by unfold Wsym; fun_prop

lemma Wsym_eq_zero (k : ℂ) : Wsym k = 0 ↔ k ∈ Kset := by
  have hq := q_pos
  rw [Wsym, ← q_sq, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]
  change _ ↔ ‖k‖ = 1 ∨ ‖k‖ = q
  constructor
  · rintro (h | h)
    · left; exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact h.symm)
    · right; exact (sq_eq_sq₀ (norm_nonneg _) hq.le).1 h.symm
  · rintro (h | h)
    · left; rw [h, one_pow]
    · right; rw [h]

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω]

open Classical in
/-- the spectral measure of a field -/
noncomputable def spm (P : Measure Ω) (f : Ω → ℝ) : Measure ℂ := if h : ∃ μ, IsSpectral P f μ then h.choose else 0

/-- the elastic energy `𝔼 (Lφ)² = ∫ L(k)² dF(k)` with `L = (Δ+1)(Δ+q²)`, a number in `[0,∞]` -/
noncomputable def elast (P : Measure Ω) (f : Ω → ℝ) : ℝ≥0∞ := ∫⁻ k, ENNReal.ofReal (Wsym k) ∂(spm P f)

/-- the energy `E_{r,C}(φ) = C 𝔼 (Lφ)² + 𝔼[r φ² - φ³ + φ⁴]`, which is `+∞` if the elastic energy is infinite -/
noncomputable def energyC (P : Measure Ω) (r C : ℝ) (f : Ω → ℝ) : EReal :=
  ((ENNReal.ofReal C * elast P f : ℝ≥0∞) : EReal) + (energyF P r f : EReal)

lemma IsSpectral.spm_eq {P : Measure Ω} {f : Ω → ℝ} {μ : Measure ℂ} (h : IsSpectral P f μ) : spm P f = μ := by
  have h' : ∃ μ, IsSpectral P f μ := ⟨μ, h⟩
  rw [spm, dif_pos h']; exact h'.choose_spec.unique h

variable [MeasurableVAdd₂ ℂ Ω] {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

lemma spm_eq (hf : MemLp f 4 P) : spm P f = specF (toL4 hf) := (isSpectral_specF hf).spm_eq

instance (P : Measure Ω) (f : Ω → ℝ) : IsFiniteMeasure (spm P f) := by
  unfold spm
  split_ifs with h
  · exact h.choose_spec.finite
  · infer_instance

lemma energyC_le_iff {r C e : ℝ} : energyC P r C f ≤ e ↔
    ENNReal.ofReal C * elast P f ≠ ∞ ∧ (ENNReal.ofReal C * elast P f).toReal + energyF P r f ≤ e := by
  unfold energyC
  rcases eq_or_ne (ENNReal.ofReal C * elast P f) ∞ with h | h
  · rw [h]
    simp only [EReal.coe_ennreal_top, ne_eq, not_true_eq_false, false_and, iff_false, not_le]
    rw [EReal.top_add_coe]; exact EReal.coe_lt_top _
  · rw [← EReal.coe_ennreal_toReal h, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact ⟨fun h1 => ⟨h, h1⟩, fun h1 => h1.2⟩

lemma energyF_le_energyC (r C : ℝ) : (energyF P r f : EReal) ≤ energyC P r C f := by
  unfold energyC
  have : (0 : EReal) ≤ ((ENNReal.ofReal C * elast P f : ℝ≥0∞) : EReal) := EReal.coe_ennreal_nonneg _
  calc (energyF P r f : EReal) = 0 + energyF P r f := (zero_add _).symm
    _ ≤ _ := add_le_add_left this _

/-- In the sharp limit the elastic energy vanishes. -/
lemma elast_eq_zero (hf : MemLp f 4 P) : elast P f = 0 ↔ SharpField P f := by
  rw [elast, lintegral_eq_zero_iff (by exact (Wsym_continuous.measurable.ennreal_ofReal)), sharp_iff hf, spm_eq hf]
  refine eventually_congr (Eventually.of_forall fun k => ?_)
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero]
  rw [← Wsym_eq_zero]
  exact ⟨fun h => le_antisymm h (Wsym_nonneg k), fun h => h.le⟩

lemma energyC_sharp (hf : MemLp f 4 P) (hs : SharpField P f) (r C : ℝ) : energyC P r C f = energyF P r f := by
  rw [energyC, (elast_eq_zero hf).2 hs]; simp

/-! ### A priori bounds -/

lemma pot_ge (r v : ℝ) (hr : 0 ≤ r) : v ^ 4 / 2 - v ^ 2 / 2 ≤ r * v ^ 2 - v ^ 3 + v ^ 4 := by
  nlinarith [sq_nonneg (v * (v - 1)), mul_nonneg hr (sq_nonneg v)]

lemma m2_sq_le (hf : MemLp f 4 P) : (∫ ω, f ω ^ 2 ∂P) ^ 2 ≤ ∫ ω, f ω ^ 4 ∂P := by
  have h1 := int2 hf
  have h2 := int4 hf
  set m := ∫ ω, f ω ^ 2 ∂P
  have h3 : 0 ≤ ∫ ω, (f ω ^ 2 - m) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have e : ∀ ω, (f ω ^ 2 - m) ^ 2 = f ω ^ 4 - 2 * m * f ω ^ 2 + m ^ 2 := fun ω => by ring
  simp only [e] at h3
  have h4 : ∫ ω, (f ω ^ 4 - 2 * m * f ω ^ 2 + m ^ 2) ∂P = ∫ ω, (f ω ^ 4 - 2 * m * f ω ^ 2) ∂P + ∫ _, m ^ 2 ∂P :=
    integral_add (h2.sub (h1.const_mul (2 * m))) (integrable_const _)
  have h5 : ∫ ω, (f ω ^ 4 - 2 * m * f ω ^ 2) ∂P = ∫ ω, f ω ^ 4 ∂P - ∫ ω, 2 * m * f ω ^ 2 ∂P :=
    integral_sub h2 (h1.const_mul (2 * m))
  rw [h4, h5, integral_const_mul] at h3
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at h3
  nlinarith

/-- Fields with nonpositive energy are bounded in `L²`. -/
lemma m2_lt_one (hf : MemLp f 4 P) {r : ℝ} (hr : 0 ≤ r) (h : energyF P r f ≤ 0) : ∫ ω, f ω ^ 2 ∂P ≤ 1 := by
  have h1 := int2 hf
  have h2 := int4 hf
  have h3 : (∫ ω, f ω ^ 4 ∂P) / 2 - (∫ ω, f ω ^ 2 ∂P) / 2 ≤ energyF P r f := by
    rw [energyF, ← integral_div, ← integral_div, ← integral_sub (h2.div_const _) (h1.div_const _)]
    exact integral_mono ((h2.div_const _).sub (h1.div_const _)) (((h1.const_mul r).sub (int3 hf)).add h2) fun ω => pot_ge r (f ω) hr
  have h4 := m2_sq_le hf
  have h5 : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  by_contra h6
  push Not at h6
  nlinarith

lemma energyF_ge (hf : MemLp f 4 P) {r : ℝ} (hr : 0 ≤ r) : -1 ≤ energyF P r f := by
  have h1 : (∫ _, (-1 : ℝ) ∂P) ≤ energyF P r f := by
    refine integral_mono (integrable_const _) (((int2 hf).const_mul r).sub (int3 hf) |>.add (int4 hf)) fun ω => ?_
    have := pot_ge r (f ω) hr
    simp only
    nlinarith [sq_nonneg (f ω ^ 2 - 1)]
  simpa using h1

lemma elast_le (hf : MemLp f 4 P) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 < C) (h : energyC P r C f ≤ (0 : ℝ)) :
    elast P f ≤ ENNReal.ofReal (1 / C) := by
  obtain ⟨h1, h2⟩ := energyC_le_iff.1 h
  have h3 := energyF_ge hf hr
  have h4 : (ENNReal.ofReal C * elast P f).toReal ≤ 1 := by linarith
  have h5 : ENNReal.ofReal C * elast P f ≤ 1 := by
    rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h4
  rw [one_div, ENNReal.ofReal_inv_of_pos hC, ← one_mul (ENNReal.ofReal C)⁻¹, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hC)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h5

end Dodecagonal
