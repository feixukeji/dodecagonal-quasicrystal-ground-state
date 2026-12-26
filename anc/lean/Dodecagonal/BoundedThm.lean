import Dodecagonal.Bounded
import Dodecagonal.Upper

/-! # Theorem 9.4 and Theorem 1.2 (c), lower bound -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped SchwartzMap InnerProductSpace ENNReal

section
variable {Ω : Type u} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {φ f : Ω → ℝ} {M : ℝ}

lemma spm_class (hf : MemLp f 4 P) {G : Lp ℂ 2 P} (hG : G =ᵐ[P] fun ω => (f ω : ℂ)) : spm P f = (R2 P).spec G := by
  rw [spm_eq hf, specF]
  congr 1
  apply Lp.ext
  exact ((incl_coe _).trans (toL4_coe hf)).trans hG.symm
lemma spm_congr (hf : MemLp f 4 P) (h : f =ᵐ[P] φ) : spm P f = spm P φ := by
  have hφ : MemLp φ 4 P := hf.ae_eq h
  have h1 : (incl P (toL4 hf) : Ω → ℂ) =ᵐ[P] fun ω => (f ω : ℂ) := (incl_coe _).trans (toL4_coe hf)
  rw [spm_class hf h1, spm_class hφ (h1.trans (h.mono fun ω hω => by simp only [hω]))]
lemma energyC_congr (hf : MemLp f 4 P) (h : f =ᵐ[P] φ) (r C : ℝ) : energyC P r C f = energyC P r C φ := by
  have hφ : MemLp φ 4 P := hf.ae_eq h
  rw [energyC, energyC, elast, elast, spm_congr hf h, energyF_eq hf, energyF_eq hφ]
  have e : ∀ n : ℕ, ∫ ω, f ω ^ n ∂P = ∫ ω, φ ω ^ n ∂P := fun n => integral_congr_ae (h.mono fun ω hω => by simp only [hω])
  rw [e, e, e]

/-- a field bounded almost surely agrees with one that is bounded everywhere -/
lemma exists_bdd (hf : AEStronglyMeasurable φ P) (hb : ∀ᵐ ω ∂P, |φ ω| ≤ M) (hM : 0 ≤ M) : ∃ g : Ω → ℝ, Measurable g ∧ (∀ ω, |g ω| ≤ M) ∧ g =ᵐ[P] φ := by
  obtain ⟨g, hg, e⟩ := hf
  refine ⟨fun ω => max (-M) (min M (g ω)), measurable_const.max (measurable_const.min hg.measurable), fun ω => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  filter_upwards [e, hb] with ω h1 h2
  rw [← h1]
  have := abs_le.1 h2
  rw [min_eq_right this.2, max_eq_right this.1]

lemma rs_elast (hf : MemLp f 4 P) {G : Lp ℂ 2 P} {a : ℂ → ℝ} (ha : Bmr a) (hG : ((R2 P).rs G a : Lp ℂ 2 P) =ᵐ[P] fun ω => (f ω : ℂ))
    (hi : Integrable (fun k => a k ^ 2 * Wsym k) ((R2 P).spec G)) :
    elast P f = ENNReal.ofReal (∫ k, a k ^ 2 * Wsym k ∂((R2 P).spec G)) := by
  rw [elast, spm_class hf hG, rs, (R2 P).spec_sp (ha.bmu.memLp _), lintegral_withDensity_eq_lintegral_mul₀, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun k => mul_nonneg (sq_nonneg _) (Wsym_nonneg k))]
  · refine lintegral_congr fun k => ?_
    simp only [Pi.mul_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
  · have : (fun k => ENNReal.ofReal (‖((a k : ℝ) : ℂ)‖ ^ 2)) = fun k => ENNReal.ofReal (a k ^ 2) := by funext k; simp
    rw [this]; exact (ha.1.pow_const 2).ennreal_ofReal.aemeasurable
  · exact Wsym_continuous.measurable.ennreal_ofReal.aemeasurable

variable (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M)
lemma uR_mem : MemLp (uR h1 h2) 4 P := bmem (uR_meas h1 h2) (uR_le h1 h2)
lemma hR_mem : MemLp (hR h1 h2) 4 P := bmem (hR_meas h1 h2) (hR_le h1 h2)
lemma EU_eq (hE : elast P φ ≠ ∞) : elast P (uR h1 h2) = ENNReal.ofReal (EU P φ) := by
  have hi := mulW_int hE chi_meas chi_abs
  have e : ((R2 P).rs (gc P h1 h2) chi : Lp ℂ 2 P) =ᵐ[P] fun ω => (uR h1 h2 ω : ℂ) := by
    rw [← cl_u (bmc h1 h2) (gc_ae h1 h2)]
    exact (cl_coe _).trans (Eventually.of_forall fun ω => uR_eq h1 h2 ω)
  rw [← gc_spec (P := P) h1 h2] at hi
  rw [rs_elast (uR_mem h1 h2) chi_bmr e hi, gc_spec, EU]
lemma EH_eq (hE : elast P φ ≠ ∞) : elast P (hR h1 h2) = ENNReal.ofReal (EH P φ) := by
  have hi := mulW_int hE chi_bmr'.1 chi_abs'
  have e : ((R2 P).rs (gc P h1 h2) (fun k => 1 - chi k) : Lp ℂ 2 P) =ᵐ[P] fun ω => (hR h1 h2 ω : ℂ) := by
    rw [← cl_h (bmc h1 h2) (gc_ae h1 h2)]; exact h_ae h1 h2
  rw [← gc_spec (P := P) h1 h2] at hi
  rw [rs_elast (hR_mem h1 h2) chi_bmr' e hi, gc_spec, EH]
end

/-- **Theorem 9.4 with the polynomial cut-off** of `Cont.lean` in `Σ_t`; see `BoundedSigma.lean` for the version with the `Σ_t` of Theorem 8.1. Given `M` there are `C₀` and `K` such that for `C ≥ C₀`, `r = r(t)` with `t ∈ [4/141, 22/705]`
(that is, `r ∈ [352/3525, 16/141]`) and every stationary field with `|φ| ≤ M` and finite elastic energy, with `u = χ(D) φ`, `h = φ - u`,
`E_{r,C}(φ) ≥ e(r) + t³ Σ_t[u/t] + (C/2) (𝔼(Lu)² + 𝔼(Lh)²) - (K/C) 𝔼φ²`. -/
theorem theorem_9_4_poly {M : ℝ} (hM : 0 ≤ M) : ∃ K C₀ : ℝ, 0 ≤ K ∧ 1 ≤ C₀ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ) (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M),
      ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 → 0 ≤ Sg P t (psA h1 h2 t) (psB h1 h2 t) ∧ ∀ C : ℝ, C₀ ≤ C → elast P φ ≠ ∞ →
        ((eOf t + t ^ 3 * Sg P t (psA h1 h2 t) (psB h1 h2 t) + C / 2 * ((elast P (uR h1 h2)).toReal + (elast P (hR h1 h2)).toReal) - K / C * ∫ ω, φ ω ^ 2 ∂P : ℝ) : EReal)
          ≤ energyC P (rOf t) C φ := by
  obtain ⟨K, C₀, hK, hC₀, h⟩ := bounded_core.{u} hM
  refine ⟨K, C₀, hK, hC₀, fun Ω _ _ _ P _ _ φ h1 h2 t ht1 ht2 => ⟨Sg_nonneg ht1 ht2 (near2_smul (nearAB h1 h2) _), fun C hC hE => ?_⟩⟩
  have h3 := h Ω P φ h1 h2 hE t ht1 ht2 C hC
  have hC0 : 0 ≤ C := by linarith
  rw [EU_eq h1 h2 hE, EH_eq h1 h2 hE, ENNReal.toReal_ofReal (EU_nonneg φ), ENNReal.toReal_ofReal (EH_nonneg φ)]
  have e : energyC P (rOf t) C φ = ((C * (elast P φ).toReal + energyF P (rOf t) φ : ℝ) : EReal) := by
    have k : C * (elast P φ).toReal = (ENNReal.ofReal C * elast P φ).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]
    rw [energyC, EReal.coe_add, k, EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE)]
  rw [e]
  exact EReal.coe_le_coe_iff.2 h3

/-- the lower bound with a constant proportional to the mean square, for fields that are bounded almost surely -/
theorem bdd_lower {M : ℝ} (hM : 0 ≤ M) : ∃ K C₀ : ℝ, 0 ≤ K ∧ 1 ≤ C₀ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ), AEStronglyMeasurable φ P → (∀ᵐ ω ∂P, |φ ω| ≤ M) →
      ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 → ∀ C : ℝ, C₀ ≤ C → ((eOf t - K / C * ∫ ω, φ ω ^ 2 ∂P : ℝ) : EReal) ≤ energyC P (rOf t) C φ := by
  obtain ⟨K, C₀, hK, hC₀, h⟩ := theorem_9_4_poly.{u} hM
  refine ⟨K, C₀, hK, hC₀, fun Ω _ _ _ P _ _ φ hφ hb t ht1 ht2 C hC => ?_⟩
  obtain ⟨g, h1, h2, e⟩ := exists_bdd hφ hb hM
  have hC0 : 0 < C := by linarith
  have e2 : ∫ ω, g ω ^ 2 ∂P = ∫ ω, φ ω ^ 2 ∂P := integral_congr_ae (e.mono fun ω hω => by simp only [hω])
  rw [← energyC_congr (bmem h1 h2) e, ← e2]
  by_cases hE : elast P g = ∞
  · rw [energyC, hE, ENNReal.mul_top (by simpa using hC0)]
    simp
  obtain ⟨hs, h3⟩ := h Ω P g h1 h2 t ht1 ht2
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (h3 C hC hE)
  have k1 : 0 ≤ t ^ 3 * Sg P t (psA h1 h2 t) (psB h1 h2 t) := mul_nonneg (by positivity) hs
  have k2 : 0 ≤ C / 2 * ((elast P (uR h1 h2)).toReal + (elast P (hR h1 h2)).toReal) := by positivity
  linarith

lemma eOf_nonpos {t : ℝ} (h : 4 / 141 ≤ t) : eOf t ≤ 0 := by
  rw [eOf]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
lemma rOf_nonneg' {t : ℝ} (h1 : 4 / 141 ≤ t) (h2 : t ≤ 22 / 705) : 0 ≤ rOf t := by rw [rOf]; nlinarith

/-- **Theorem 1.2 (c), lower bound.** If `r = r(t) ∈ [352/3525, 16/141]` and `|φ| ≤ M`, then `E_{r,C}(φ) ≥ e(r) - K_M/C`. -/
theorem theorem_1_2_c_lower {M : ℝ} (hM : 0 ≤ M) : ∃ K : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ), AEStronglyMeasurable φ P → (∀ᵐ ω ∂P, |φ ω| ≤ M) →
      ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 → ∀ C : ℝ, 0 < C → ((eOf t - K / C : ℝ) : EReal) ≤ energyC P (rOf t) C φ := by
  obtain ⟨K, C₀, hK, hC₀, h⟩ := bdd_lower.{u} hM
  refine ⟨max (K * M ^ 2) C₀, fun Ω _ _ _ P _ _ φ hφ hb t ht1 ht2 C hC => ?_⟩
  have hmem : MemLp φ 4 P := MemLp.of_bound hφ M hb
  rcases le_total C₀ C with hC' | hC'
  · refine le_trans (EReal.coe_le_coe_iff.2 ?_) (h Ω P φ hφ hb t ht1 ht2 C hC')
    have h3 : ∫ ω, φ ω ^ 2 ∂P ≤ M ^ 2 := by
      have := integral_mono_ae (int2 hmem) (integrable_const (M ^ 2)) (hb.mono fun ω hω => by
        simp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
      simpa using this
    have h4 : K / C * ∫ ω, φ ω ^ 2 ∂P ≤ max (K * M ^ 2) C₀ / C := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left h3 hK).trans (le_max_left _ _)) hC.le
    linarith
  · refine le_trans (EReal.coe_le_coe_iff.2 ?_) (energyF_le_energyC (rOf t) C)
    have h3 := energyF_ge hmem (rOf_nonneg' ht1 ht2)
    have h4 := eOf_nonpos ht1
    have h5 : 1 ≤ max (K * M ^ 2) C₀ / C := by rw [le_div_iff₀ hC, one_mul]; exact hC'.trans (le_max_right _ _)
    linarith

/-- **Theorem 9.4, near minimizers**: if `E_{r,C}(φ) ≤ min E_{r,C} + K'/C`, then `t³ Σ_t[u/t] ≤ K/C`, `𝔼(Lu)² ≤ K/C²` and `𝔼h² ≤ K/C²`. -/
theorem theorem_9_4_poly_near {M : ℝ} (hM : 0 ≤ M) (K' : ℝ) : ∃ K C₀ : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ) (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M),
      ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 → ∀ C : ℝ, C₀ ≤ C → energyC P (rOf t) C φ ≤ Emin (rOf t) C + ((K' / C : ℝ) : EReal) →
        t ^ 3 * Sg P t (psA h1 h2 t) (psB h1 h2 t) ≤ K / C ∧ (elast P (uR h1 h2)).toReal ≤ K / C ^ 2 ∧ ∫ ω, hR h1 h2 ω ^ 2 ∂P ≤ K / C ^ 2 := by
  obtain ⟨K, C₀, hK, hC₀, h⟩ := theorem_9_4_poly.{u} hM
  refine ⟨200000 ^ 2 * (2 * (|K'| + K * M ^ 2)), C₀, fun Ω _ _ _ P _ _ φ h1 h2 t ht1 ht2 C hC he => ?_⟩
  have hC0 : 0 < C := by linarith
  have h3 : energyC P (rOf t) C φ ≤ ((eOf t + K' / C : ℝ) : EReal) := by
    rw [EReal.coe_add]; exact he.trans (add_le_add_left (Emin_le_eOf t hC0) _)
  have hE : elast P φ ≠ ∞ := by
    have h4 := (energyC_le_iff.1 h3).1
    intro h5
    rw [h5, ENNReal.mul_top (by simpa using hC0)] at h4
    exact h4 rfl
  obtain ⟨hs, h4⟩ := h Ω P φ h1 h2 t ht1 ht2
  have h5 := EReal.coe_le_coe_iff.1 ((h4 C hC hE).trans h3)
  have h6 : ∫ ω, φ ω ^ 2 ∂P ≤ M ^ 2 := by
    have := integral_mono (int2 (bmem (P := P) h1 h2)) (integrable_const (M ^ 2)) (fun ω => by
      simp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h2 ω) 2)
    simpa using this
  have k1 : 0 ≤ t ^ 3 * Sg P t (psA h1 h2 t) (psB h1 h2 t) := mul_nonneg (by positivity) hs
  have k2 : 0 ≤ (elast P (uR h1 h2)).toReal := ENNReal.toReal_nonneg
  have k3 : 0 ≤ (elast P (hR h1 h2)).toReal := ENNReal.toReal_nonneg
  have k4 : K / C * ∫ ω, φ ω ^ 2 ∂P ≤ K * M ^ 2 / C := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hK) hC0.le
  have k5 : K' / C ≤ |K'| / C := div_le_div_of_nonneg_right (le_abs_self _) hC0.le
  set D := |K'| + K * M ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have k6 : |K'| / C + K * M ^ 2 / C = D / C := by rw [hD]; ring
  have k7 : 0 ≤ C / 2 * (elast P (uR h1 h2)).toReal := by positivity
  have k8 : 0 ≤ C / 2 * (elast P (hR h1 h2)).toReal := by positivity
  have k9 : 0 ≤ D / C := by positivity
  have hdiv : ∀ x : ℝ, C / 2 * x ≤ D / C → x ≤ 2 * D / C ^ 2 := by
    intro x hx
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hx (show 0 ≤ 2 * C by positivity)
    have e : D / C * (2 * C) = 2 * D := by field_simp
    rw [e] at this
    linarith
  have a1 := hdiv _ (by linarith : C / 2 * (elast P (uR h1 h2)).toReal ≤ D / C)
  have a2 := hdiv _ (by linarith : C / 2 * (elast P (hR h1 h2)).toReal ≤ D / C)
  have a3 := h2_le (P := P) h1 h2 hE
  rw [EH_eq h1 h2 hE, ENNReal.toReal_ofReal (EH_nonneg φ)] at a2
  have b1 : D / C ≤ 200000 ^ 2 * (2 * D) / C := div_le_div_of_nonneg_right (by linarith) hC0.le
  have b2 : 2 * D / C ^ 2 ≤ 200000 ^ 2 * (2 * D) / C ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨by linarith, a1.trans b2, a3.trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left a2 (by norm_num)
end Dodecagonal
