import Dodecagonal.QCEq

/-! # Averages along orbits, pointwise -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

lemma orbit_aesm {ν : Measure ℂ} [SFinite ν] {g : Ω → ℂ} (hg : AEStronglyMeasurable g P) :
    AEStronglyMeasurable (fun z : ℂ × Ω => g (z.1 +ᵥ z.2)) (ν.prod P) := by
  obtain ⟨g', h1, h2⟩ := hg
  refine ⟨fun z => g' (z.1 +ᵥ z.2), meas_orbit h1, ?_⟩
  let N := toMeasurable P {ω | ¬ g ω = g' ω}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact h2
  have hm : MeasurableSet {z : ℂ × Ω | z.1 +ᵥ z.2 ∈ N} := MeasurableVAdd₂.measurable_vadd hN
  have h3 : (ν.prod P) {z : ℂ × Ω | z.1 +ᵥ z.2 ∈ N} = 0 := by
    rw [Measure.prod_apply hm, lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)]
    exact Eventually.of_forall fun x =>
      ((mp_vadd P x).measure_preimage hN.nullMeasurableSet).trans hN0
  have h4 : ∀ᵐ z ∂(ν.prod P), ¬ (z.1 +ᵥ z.2 ∈ N) := by rw [ae_iff]; simpa using h3
  filter_upwards [h4] with z hz
  by_contra h5
  exact hz (subset_toMeasurable _ _ h5)

/-- the integrand of an orbit average is integrable on the product -/
lemma orbit_integrable {ν : Measure ℂ} [SFinite ν] {w : ℂ → ℂ} (hw : Integrable w ν) {g : Ω → ℂ}
    (hg : Integrable g P) : Integrable (fun z : ℂ × Ω => w z.1 * g (z.1 +ᵥ z.2)) (ν.prod P) := by
  have hm : AEStronglyMeasurable (fun z : ℂ × Ω => w z.1 * g (z.1 +ᵥ z.2)) (ν.prod P) :=
    hw.1.comp_fst.mul (orbit_aesm hg.1)
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
  · have h := ((mp_vadd P x).integrable_comp_of_integrable hg).const_mul (w x)
    exact h
  have e : ∀ x : ℂ, ∫ ω, ‖w x * g (x +ᵥ ω)‖ ∂P = ‖w x‖ * ∫ ω, ‖g ω‖ ∂P := by
    intro x
    simp only [norm_mul]
    rw [integral_const_mul]
    congr 1
    have h := (mp_vadd P x).map_eq
    conv_rhs => rw [← h]
    rw [integral_map (mp_vadd P x).measurable.aemeasurable (by rw [h]; exact hg.1.norm)]
  simp only [e]
  exact hw.norm.mul_const _

/-- The operators `op ν w` are averages along the orbits. -/
theorem op_coe {ν : Measure ℂ} [SFinite ν] {w : ℂ → ℂ} (hw : Integrable w ν) (g : Lp ℂ 2 P) :
    ((R2 P).op ν w g : Ω → ℂ) =ᵐ[P] fun ω => ∫ y, w y * g (y +ᵥ ω) ∂ν := by
  have hg : Integrable g P := (Lp.memLp g).integrable (by norm_num)
  have hi := orbit_integrable (P := P) hw hg
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp _).integrable (by norm_num)) hi.integral_prod_right ?_
  intro s hs _
  have h1 : ∀ u : Lp ℂ 2 P, ∫ ω in s, u ω ∂P = ⟪indicatorConstLp 2 hs (measure_ne_top P s) (1 : ℂ), u⟫_ℂ := by
    intro u; rw [L2.inner_indicatorConstLp_one]
  rw [h1]
  refine (integral_inner ((R2 P).op_integrable hw g) _).symm.trans ?_
  have hi' : Integrable (fun z : ℂ × Ω => w z.1 * g (z.1 +ᵥ z.2)) (ν.prod (P.restrict s)) := by
    have : ν.prod (P.restrict s) = (ν.prod P).restrict (Set.univ ×ˢ s) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [this]; exact hi.restrict
  rw [integral_integral_swap (f := fun ω y => w y * g (y +ᵥ ω)) hi'.swap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [inner_smul_right]
  rw [integral_const_mul, ← h1]
  congr 1
  exact setIntegral_congr_ae hs ((R2_coe y g).mono fun ω h _ => h)

end Dodecagonal
