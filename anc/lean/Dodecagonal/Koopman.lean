import Mathlib

/-!
# Translations on `L^p` of a stationary probability space

`Ω` is a probability space with a measurable, measure preserving action of the translations of the
plane `ℂ = ℝ²`. We prove that the translations act on `L^p(Ω)`, `1 ≤ p < ∞`, as a strongly
continuous group of isometries.
-/

namespace Dodecagonal
open MeasureTheory Filter Topology
open scoped ENNReal

section plane

/-- Continuity of translations in `L^p(ℂ)`. -/
lemma tendsto_translate {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (h1 : 1 ≤ p) (hp : p ≠ ∞)
    {g : ℂ → E} (hg : MemLp g p volume) :
    Tendsto (fun y : ℂ => eLpNorm (fun z => g (y + z) - g z) p volume) (𝓝 0) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨h1⟩
  let T : C(ℂ, C(ℂ, ℂ)) := ContinuousMap.curry ⟨fun q : ℂ × ℂ => q.1 + q.2, by fun_prop⟩
  have hT : ∀ y, MeasurePreserving (T y) (volume : Measure ℂ) volume :=
    fun y => measurePreserving_add_left volume y
  have hc : Continuous fun y : ℂ => Lp.compMeasurePreserving (T y) (hT y) (hg.toLp g) :=
    Continuous.compMeasurePreservingLp continuous_const T.continuous hT hp
  have h2 := (tendsto_iff_edist_tendsto_0.1 (hc.tendsto 0))
  refine h2.congr fun y => ?_
  rw [Lp.edist_def]
  apply eLpNorm_congr_ae
  have e1 := Lp.coeFn_compMeasurePreserving (hg.toLp g) (hT y)
  have e2 := Lp.coeFn_compMeasurePreserving (hg.toLp g) (hT 0)
  have e3 := (hT y).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp
  have e4 := (hT 0).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp
  filter_upwards [e1, e2, e3, e4] with z h1 h2 h3 h4
  simp only [Pi.sub_apply]
  rw [h1, h2, h3, h4]
  simp [T]

end plane

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
  {E : Type*} [NormedAddCommGroup E]

lemma mp_vadd (P : Measure Ω) [VAddInvariantMeasure ℂ Ω P] (x : ℂ) :
    MeasurePreserving (fun ω : Ω => x +ᵥ ω) P P := measurePreserving_vadd x P

lemma meas_orbit {f : Ω → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun q : ℂ × Ω => f (q.1 +ᵥ q.2) :=
  hf.comp_measurable (MeasurableVAdd₂.measurable_vadd)

lemma continuous_aux {p : ℝ≥0∞} (h1 : 1 ≤ p) (hp : p ≠ ∞) {f : Ω → E} (hf : StronglyMeasurable f)
    (hfp : MemLp f p P) :
    Tendsto (fun y : ℂ => ∫⁻ ω, ‖f (y +ᵥ ω) - f ω‖ₑ ^ p.toReal ∂P) (𝓝 0) (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have hr : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp h1
  have hr0 : 0 < p.toReal := by linarith
  set B1 := Metric.ball (0:ℂ) 1
  set B2 := Metric.ball (0:ℂ) 2
  have m1 : MeasurableSet B1 := measurableSet_ball
  have m2 : MeasurableSet B2 := measurableSet_ball
  have hv1 : volume B1 ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have hv1' : volume B1 ≠ ∞ := measure_ball_lt_top.ne
  have hv2' : volume B2 ≠ ∞ := measure_ball_lt_top.ne
  have mo := meas_orbit hf
  -- joint measurability
  have mj : ∀ y : ℂ, Measurable fun q : ℂ × Ω => ‖f ((y + q.1) +ᵥ q.2) - f (q.1 +ᵥ q.2)‖ₑ ^ p.toReal := by
    intro y
    have : StronglyMeasurable fun q : ℂ × Ω => f ((y + q.1) +ᵥ q.2) :=
      mo.comp_measurable (g := fun q : ℂ × Ω => ((y + q.1, q.2) : ℂ × Ω)) (by fun_prop)
    exact ((this.sub mo).enorm).pow_const _
  have mj0 : Measurable fun q : ℂ × Ω => ‖f (q.1 +ᵥ q.2)‖ₑ ^ p.toReal := mo.enorm.pow_const _
  have hfin : ∫⁻ ω, ‖f ω‖ₑ ^ p.toReal ∂P ≠ ∞ :=
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hfp.eLpNorm_lt_top).ne
  have hinv : ∀ z : ℂ, ∫⁻ ω, ‖f (z +ᵥ ω)‖ₑ ^ p.toReal ∂P = ∫⁻ ω, ‖f ω‖ₑ ^ p.toReal ∂P := fun z =>
    (mp_vadd P z).lintegral_comp (f := fun ω => ‖f ω‖ₑ ^ p.toReal) (hf.enorm.pow_const _)
  -- the averaged function
  let H : ℂ → Ω → ℝ≥0∞ := fun y ω => ∫⁻ z in B1, ‖f ((y + z) +ᵥ ω) - f (z +ᵥ ω)‖ₑ ^ p.toReal
  have eH : ∀ y : ℂ, ∫⁻ ω, H y ω ∂P = volume B1 * ∫⁻ ω, ‖f (y +ᵥ ω) - f ω‖ₑ ^ p.toReal ∂P := by
    intro y
    have : ∀ z : ℂ, ∫⁻ ω, ‖f ((y + z) +ᵥ ω) - f (z +ᵥ ω)‖ₑ ^ p.toReal ∂P
        = ∫⁻ ω, ‖f (y +ᵥ ω) - f ω‖ₑ ^ p.toReal ∂P := by
      intro z
      have hm : Measurable fun ω : Ω => ‖f (y +ᵥ ω) - f ω‖ₑ ^ p.toReal :=
        ((hf.comp_measurable (measurable_const_vadd y)).sub hf).enorm.pow_const _
      rw [← (mp_vadd P z).lintegral_comp hm]
      simp [add_vadd]
    show ∫⁻ ω, (∫⁻ z in B1, ‖f ((y + z) +ᵥ ω) - f (z +ᵥ ω)‖ₑ ^ p.toReal) ∂P = _
    rw [lintegral_lintegral_swap
      (f := fun ω z => ‖f ((y + z) +ᵥ ω) - f (z +ᵥ ω)‖ₑ ^ p.toReal)
      ((mj y).comp measurable_swap).aemeasurable]
    simp only [this]
    rw [setLIntegral_const, mul_comm]
  let N : Ω → ℝ≥0∞ := fun ω => ∫⁻ z in B2, ‖f (z +ᵥ ω)‖ₑ ^ p.toReal
  have mN : Measurable N := by
    have : Measurable fun q : Ω × ℂ => ‖f (q.2 +ᵥ q.1)‖ₑ ^ p.toReal := mj0.comp measurable_swap
    exact this.lintegral_prod_right'
  have iN : ∫⁻ ω, N ω ∂P ≠ ∞ := by
    show ∫⁻ ω, (∫⁻ z in B2, ‖f (z +ᵥ ω)‖ₑ ^ p.toReal) ∂P ≠ _
    rw [lintegral_lintegral_swap (f := fun ω z => ‖f (z +ᵥ ω)‖ₑ ^ p.toReal)
      (mj0.comp measurable_swap).aemeasurable]
    simp only [hinv]
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top hfin hv2'
  have key : Tendsto (fun y : ℂ => ∫⁻ ω, H y ω ∂P) (𝓝 0) (𝓝 (∫⁻ _, 0 ∂P)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun ω => 2 ^ (p.toReal - 1) * (2 * N ω)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun y => ?_
      have : Measurable fun q : Ω × ℂ => ‖f ((y + q.2) +ᵥ q.1) - f (q.2 +ᵥ q.1)‖ₑ ^ p.toReal :=
        (mj y).comp measurable_swap
      exact this.lintegral_prod_right'
    · filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with y hy
      refine Eventually.of_forall fun ω => ?_
      have ms : ∀ c : ℂ, Measurable fun z : ℂ => ‖f ((c + z) +ᵥ ω)‖ₑ ^ p.toReal := fun c =>
        mj0.comp (g := fun q : ℂ × Ω => ‖f (q.1 +ᵥ q.2)‖ₑ ^ p.toReal)
          (f := fun z : ℂ => ((c + z, ω) : ℂ × Ω)) (by fun_prop)
      have ms0 : Measurable fun z : ℂ => ‖f (z +ᵥ ω)‖ₑ ^ p.toReal := by simpa using ms 0
      calc H y ω ≤ ∫⁻ z in B1, 2 ^ (p.toReal - 1) *
            (‖f ((y + z) +ᵥ ω)‖ₑ ^ p.toReal + ‖f (z +ᵥ ω)‖ₑ ^ p.toReal) := by
            refine lintegral_mono fun z => ?_
            refine (ENNReal.rpow_le_rpow (enorm_sub_le) hr0.le).trans ?_
            exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr
        _ = 2 ^ (p.toReal - 1) * ((∫⁻ z in B1, ‖f ((y + z) +ᵥ ω)‖ₑ ^ p.toReal)
              + ∫⁻ z in B1, ‖f (z +ᵥ ω)‖ₑ ^ p.toReal) := by
            rw [← lintegral_add_left (ms y)]
            exact lintegral_const_mul _ ((ms y).add ms0)
        _ ≤ 2 ^ (p.toReal - 1) * (N ω + N ω) := by
            gcongr
            · have : ∫⁻ z in B1, ‖f ((y + z) +ᵥ ω)‖ₑ ^ p.toReal
                  = ∫⁻ z in (fun z => y + z) '' B1, ‖f (z +ᵥ ω)‖ₑ ^ p.toReal := by
                rw [← (measurePreserving_add_left volume y).setLIntegral_comp_emb
                  (measurableEmbedding_addLeft y)]
              rw [this]
              refine lintegral_mono_set ?_
              rintro _ ⟨z, hz, rfl⟩
              rw [mem_ball_zero_iff] at hz hy ⊢
              exact (norm_add_le _ _).trans_lt (by linarith)
            · refine lintegral_mono_set (Metric.ball_subset_ball (by norm_num))
        _ = _ := by rw [two_mul]
    · have h2 : (2:ℝ≥0∞) ^ (p.toReal - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
      rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ mN]
      exact ENNReal.mul_ne_top h2 (ENNReal.mul_ne_top (by simp) iN)
    · filter_upwards [ae_lt_top mN iN] with ω hω
      have mφ : StronglyMeasurable fun z : ℂ => f (z +ᵥ ω) :=
        mo.comp_measurable (g := fun z : ℂ => ((z, ω) : ℂ × Ω)) (by fun_prop)
      let ψ : ℂ → E := B2.indicator fun z => f (z +ᵥ ω)
      have hψ : MemLp ψ p volume := by
        rw [memLp_iff_eLpNorm_of_ne_zero hp0, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp
          (mφ.indicator m2).aestronglyMeasurable]
        refine lt_of_eq_of_lt ?_ hω
        show _ = ∫⁻ z in B2, ‖f (z +ᵥ ω)‖ₑ ^ p.toReal
        rw [← lintegral_indicator m2]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ B2 <;> simp [ψ, hz, hr0]
      have ht := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0 |>.comp
        (tendsto_translate h1 hp hψ)
      rw [ENNReal.zero_rpow_of_pos hr0] at ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with y hy
      simp only [Function.comp]
      have mψ : AEStronglyMeasurable (fun z => ψ (y + z) - ψ z) volume :=
        (((mφ.indicator m2).comp_measurable (measurable_const_add y)).sub
          (mφ.indicator m2)).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp mψ, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      refine (setLIntegral_mono' m1 fun z hz => ?_).trans (setLIntegral_le_lintegral B1 _)
      rw [mem_ball_zero_iff] at hz hy
      have h1 : z ∈ B2 := by rw [mem_ball_zero_iff]; linarith
      have h2 : y + z ∈ B2 := by
        rw [mem_ball_zero_iff]; exact (norm_add_le _ _).trans_lt (by linarith)
      simp [ψ, h1, h2]
  rw [lintegral_zero] at key
  have := ENNReal.Tendsto.const_mul (a := (volume B1)⁻¹) key (Or.inr (ENNReal.inv_ne_top.2 hv1))
  rw [mul_zero] at this
  refine this.congr fun y => ?_
  rw [eH, ← mul_assoc, ENNReal.inv_mul_cancel hv1 hv1', one_mul]

variable [NormedSpace ℂ E]
variable (P) in
/-- The translation by `x` on `L^p(Ω)`, `(U_x f)(ω) = f(x + ω)`. -/
noncomputable def koop (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : ℂ) : Lp E p P →ₗᵢ[ℂ] Lp E p P :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun ω : Ω => x +ᵥ ω) (mp_vadd P x)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma coeFn_koop (x : ℂ) (f : Lp E p P) : koop P E p x f =ᵐ[P] fun ω => f (x +ᵥ ω) :=
  Lp.coeFn_compMeasurePreserving f (mp_vadd P x)

lemma koop_zero (f : Lp E p P) : koop P E p 0 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_koop 0 f] with ω h
  rw [h, zero_vadd]

lemma koop_add (x y : ℂ) (f : Lp E p P) : koop P E p (x + y) f = koop P E p x (koop P E p y f) := by
  apply Lp.ext
  filter_upwards [coeFn_koop (x + y) f, coeFn_koop x (koop P E p y f),
    (mp_vadd P x).quasiMeasurePreserving.ae_eq_comp (coeFn_koop y f)] with ω h1 h2 h3
  rw [h1, h2]
  simp only [Function.comp] at h3
  rw [h3, add_comm, add_vadd]

/-- Strong continuity of the translations. -/
theorem continuous_koop (hp : p ≠ ∞) (f : Lp E p P) : Continuous fun x : ℂ => koop P E p x f := by
  have h1 : (1:ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h0 : Tendsto (fun y : ℂ => koop P E p y f) (𝓝 0) (𝓝 f) := by
    rw [tendsto_iff_edist_tendsto_0]
    obtain ⟨g, hg, hfg⟩ := (Lp.aestronglyMeasurable f)
    have hgp : MemLp g p P := (memLp_congr_ae hfg).1 (Lp.memLp f)
    have key := continuous_aux h1 hp hg hgp
    have k2 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp key
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at k2
    refine k2.congr fun y => ?_
    rw [Lp.edist_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
    simp only [Function.comp]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [coeFn_koop y f, hfg, (mp_vadd P y).quasiMeasurePreserving.ae_eq_comp hfg]
      with ω e1 e2 e3
    simp only [Function.comp] at e3
    simp only [Pi.sub_apply]
    rw [e1, e2, e3]
  rw [continuous_iff_continuousAt]
  intro x
  have e : (fun y : ℂ => koop P E p y f) = fun y => koop P E p x (koop P E p (y - x) f) := by
    funext y; rw [← koop_add]; congr 2; ring
  have h3 : Tendsto (fun y : ℂ => y - x) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y : ℂ => y - x := by fun_prop
    simpa using this.tendsto x
  rw [ContinuousAt, e]
  have h4 := ((koop P E p x).continuous.tendsto f).comp (h0.comp h3)
  simpa [Function.comp_def, koop_zero] using h4

end Dodecagonal
