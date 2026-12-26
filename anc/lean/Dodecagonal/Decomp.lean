import Dodecagonal.OpCoe

/-! # The ergodic decomposition

Every invariant probability measure for a continuous action of the plane on a Polish space is a mixture
of ergodic invariant probability measures. -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex ProbabilityTheory
open scoped ENNReal InnerProductSpace

section general
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [AddAction ℂ Ω]

/-- the events which are invariant up to null sets -/
def invS (P : Measure Ω) [MeasurableVAdd₂ ℂ Ω] [VAddInvariantMeasure ℂ Ω P] : MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[mΩ] s ∧ ∀ x : ℂ, ∀ᵐ ω ∂P, (x +ᵥ ω ∈ s ↔ ω ∈ s)
  measurableSet_empty := ⟨MeasurableSet.empty, fun x => by simp⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun x => by
    filter_upwards [hs.2 x] with ω h
    simp only [Set.mem_compl_iff, h]⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun i => (hf i).1, fun x => by
    have h := ae_all_iff.2 fun i => (hf i).2 x
    filter_upwards [h] with ω h
    simp only [Set.mem_iUnion, h]⟩

variable [MeasurableVAdd₂ ℂ Ω] {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

lemma invS_le : invS P ≤ mΩ := fun _ h => h.1

lemma exists_countable_pi [MeasurableSpace.CountablyGenerated Ω] : ∃ 𝒞 : Set (Set Ω), 𝒞.Countable ∧ IsPiSystem 𝒞 ∧
    (∀ s ∈ 𝒞, MeasurableSet s) ∧ mΩ = MeasurableSpace.generateFrom 𝒞 := by
  let G := MeasurableSpace.countableGeneratingSet Ω
  have hG : G.Countable := MeasurableSpace.countable_countableGeneratingSet
  have hGm : ∀ s ∈ G, MeasurableSet s := fun s hs => MeasurableSpace.measurableSet_countableGeneratingSet hs
  let 𝒞 : Set (Set Ω) := Set.sInter '' {F : Set (Set Ω) | F.Finite ∧ F ⊆ G}
  have hm : ∀ s ∈ 𝒞, MeasurableSet s := by
    rintro _ ⟨F, ⟨h1, h2⟩, rfl⟩
    exact MeasurableSet.sInter h1.countable fun s hs => hGm s (h2 hs)
  refine ⟨𝒞, (Set.countable_ofPred_finite_subset hG).image _, ?_, hm, ?_⟩
  · rintro _ ⟨F, ⟨h1, h2⟩, rfl⟩ _ ⟨F', ⟨h1', h2'⟩, rfl⟩ _
    exact ⟨F ∪ F', ⟨h1.union h1', Set.union_subset h2 h2'⟩, Set.sInter_union F F'⟩
  · apply le_antisymm
    · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := Ω)]
      refine MeasurableSpace.generateFrom_mono fun s hs => ⟨{s}, ⟨Set.finite_singleton s, by simpa using hs⟩, by simp⟩
    · exact MeasurableSpace.generateFrom_le hm

/-- averaging over the orbit does not change integrals over invariant sets -/
lemma setIntegral_avg {B : Set Ω} (hB : MeasurableSet B) (hi : ∀ x : ℂ, ∀ᵐ ω ∂P, (x +ᵥ ω ∈ B ↔ ω ∈ B))
    {g : Ω → ℂ} (hg : Integrable g P) (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    ∫ ω in B, ∫ y, g (y +ᵥ ω) ∂ν ∂P = ∫ ω in B, g ω ∂P := by
  have h1 := orbit_integrable (P := P) (ν := ν) (w := fun _ => 1) (integrable_const 1) hg
  simp only [one_mul] at h1
  have h2 : Integrable (fun z : ℂ × Ω => g (z.1 +ᵥ z.2)) (ν.prod (P.restrict B)) := by
    have : ν.prod (P.restrict B) = (ν.prod P).restrict (Set.univ ×ˢ B) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [this]; exact h1.restrict
  rw [integral_integral_swap (f := fun ω y => g (y +ᵥ ω)) h2.swap]
  have h3 : ∀ y : ℂ, ∫ ω in B, g (y +ᵥ ω) ∂P = ∫ ω in B, g ω ∂P := by
    intro y
    have h4 : ∫ ω, B.indicator g (y +ᵥ ω) ∂P = ∫ ω, B.indicator g ω ∂P := by
      have h := (mp_vadd P y).map_eq
      conv_rhs => rw [← h]
      rw [integral_map (mp_vadd P y).measurable.aemeasurable (by rw [h]; exact hg.1.indicator hB)]
    rw [← integral_indicator hB, ← integral_indicator hB, ← h4]
    refine integral_congr_ae ?_
    filter_upwards [hi y] with ω h
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (h.2 hω)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem fun h' => hω (h.1 h')]
  simp only [h3]; simp

variable [StandardBorelSpace Ω]

variable (P) in
/-- the ergodic components -/
noncomputable def comp : Kernel Ω Ω := (condExpKernel P (invS P)).comap id (measurable_id'' invS_le)

lemma comp_apply (ω : Ω) : comp P ω = condExpKernel P (invS P) ω := rfl

instance : IsMarkovKernel (comp P) := by unfold comp; infer_instance

/-- almost sure statements hold in almost every component -/
lemma dis_ae {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(comp P ω), p ω' := by
  have h1 := condExpKernel_comp_trim (μ := P) (invS_le (P := P))
  rw [← h1] at h
  have h2 := Measure.ae_ae_of_ae_bind (condExpKernel P (invS P)).measurable.aemeasurable h
  exact ae_of_ae_trim invS_le h2

lemma dis_integrable {F : Type*} [NormedAddCommGroup F] {g : Ω → F} (hg : Integrable g P) :
    ∀ᵐ ω ∂P, Integrable g (comp P ω) := hg.condExpKernel_ae

lemma dis_integral_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Ω → F}
    (hg : Integrable g P) : Integrable (fun ω => ∫ ω', g ω' ∂(comp P ω)) P := hg.integral_condExpKernel

/-- disintegration -/
lemma dis_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {g : Ω → F}
    (hg : Integrable g P) : ∫ ω, ∫ ω', g ω' ∂(comp P ω) ∂P = ∫ ω, g ω ∂P := by
  rw [← integral_condExp (invS_le (P := P)) (f := g)]
  exact (integral_congr_ae (condExp_ae_eq_integral_condExpKernel invS_le hg)).symm

/-- invariant functions are constant on almost every component -/
lemma dis_const {h : Ω → ℂ} (hm : Measurable h) (hi : ∀ x : ℂ, ∀ᵐ ω ∂P, h (x +ᵥ ω) = h ω) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(comp P ω), h ω' = h ω := by
  have hB := TopologicalSpace.countable_countableBasis ℂ
  have h1 : ∀ᵐ ω ∂P, ∀ U ∈ TopologicalSpace.countableBasis ℂ, h ω ∉ U → (comp P ω) (h ⁻¹' U) = 0 := by
    refine (ae_ball_iff hB).2 fun U hU => ?_
    have hUo : IsOpen U := TopologicalSpace.isOpen_of_mem_countableBasis hU
    have hs : MeasurableSet[invS P] (h ⁻¹' U) := ⟨hm hUo.measurableSet, fun x => by
      filter_upwards [hi x] with ω g; simp only [Set.mem_preimage, g]⟩
    have h2 := condExpKernel_ae_eq_condExp (μ := P) (invS_le (P := P)) (hm hUo.measurableSet)
    have h3 : P[(h ⁻¹' U).indicator (fun _ => (1 : ℝ)) | invS P] = (h ⁻¹' U).indicator fun _ => (1 : ℝ) :=
      condExp_of_stronglyMeasurable invS_le (stronglyMeasurable_const.indicator hs)
        ((integrable_const _).indicator (hm hUo.measurableSet))
    rw [h3] at h2
    filter_upwards [h2] with ω g1 g2
    have g3 : (comp P ω).real (h ⁻¹' U) = 0 := by
      refine g1.trans ?_
      rw [Set.indicator_of_notMem]; exact g2
    exact (measureReal_eq_zero_iff).1 g3
  filter_upwards [h1] with ω g
  have h4 : {ω' | ¬ h ω' = h ω} ⊆ ⋃ U ∈ {U ∈ TopologicalSpace.countableBasis ℂ | h ω ∉ U}, h ⁻¹' U := by
    intro ω' hne
    obtain ⟨U, hU, h5, h6⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open
      (show h ω' ∈ ({h ω}ᶜ : Set ℂ) from hne) isOpen_compl_singleton
    exact Set.mem_biUnion (x := U) ⟨hU, fun h7 => h6 h7 rfl⟩ h5
  refine measure_mono_null h4 ((measure_biUnion_null_iff
    (I := {U ∈ TopologicalSpace.countableBasis ℂ | h ω ∉ U}) (hB.mono fun U hU => hU.1)).2 fun U hU => g U hU.1 hU.2)

end general

section top
variable {Ω : Type*} [TopologicalSpace Ω] [PolishSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [AddAction ℂ Ω]
  [MeasurableVAdd₂ ℂ Ω] [ContinuousVAdd ℂ Ω] {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- invariance follows from invariance for a dense set of translations -/
lemma invariant_of_dense {μ : Measure Ω} [IsFiniteMeasure μ] {D : Set ℂ} (hD : Dense D)
    (h : ∀ x ∈ D, μ.map (fun ω => x +ᵥ ω) = μ) : VAddInvariantMeasure ℂ Ω μ := by
  have hm : ∀ x : ℂ, Measurable fun ω : Ω => x +ᵥ ω := fun x => (continuous_const_vadd x).measurable
  have h1 : ∀ x : ℂ, μ.map (fun ω => x +ᵥ ω) = μ := by
    intro x
    have : IsFiniteMeasure (μ.map fun ω => x +ᵥ ω) := inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (hm x).aemeasurable g.continuous.aestronglyMeasurable]
    have hc : Continuous fun x : ℂ => ∫ ω, g (x +ᵥ ω) ∂μ := by
      refine continuous_of_dominated (bound := fun _ => ‖g‖) (fun x => ?_) (fun x => ?_) (integrable_const _) ?_
      · exact (g.continuous.comp (continuous_const_vadd x)).aestronglyMeasurable
      · exact Eventually.of_forall fun ω => g.norm_coe_le_norm _
      · exact Eventually.of_forall fun ω => g.continuous.comp (continuous_id.vadd continuous_const)
    have h2 := Continuous.ext_on hD hc (continuous_const (y := ∫ ω, g ω ∂μ)) fun x hx => by
      have h3 := h x hx
      conv_rhs => rw [← h3]
      rw [integral_map (hm x).aemeasurable g.continuous.aestronglyMeasurable]
    exact congrFun h2 x
  refine ⟨fun x s hs => ?_⟩
  rw [← Measure.map_apply (hm x) hs, h1 x]

/-- almost every component is invariant -/
theorem comp_invariant : ∀ᵐ ω ∂P, VAddInvariantMeasure ℂ Ω (comp P ω) := by
  obtain ⟨𝒞, h1, h2, h3, h4⟩ := exists_countable_pi (Ω := Ω)
  obtain ⟨D, hD1, hD2⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hm : ∀ x : ℂ, Measurable fun ω : Ω => x +ᵥ ω := fun x => (continuous_const_vadd x).measurable
  have key : ∀ᵐ ω ∂P, ∀ x ∈ D, ∀ A ∈ 𝒞, comp P ω ((fun ω => x +ᵥ ω) ⁻¹' A) = comp P ω A := by
    refine (ae_ball_iff hD1).2 fun x _ => (ae_ball_iff h1).2 fun A hA => ?_
    have hA' := h3 A hA
    have e1 := condExpKernel_ae_eq_condExp (μ := P) (invS_le (P := P)) hA'
    have e2 := condExpKernel_ae_eq_condExp (μ := P) (invS_le (P := P)) (hm x hA')
    have i1 : Integrable (A.indicator fun _ => (1 : ℝ)) P := (integrable_const _).indicator hA'
    have i2 : Integrable (((fun ω => x +ᵥ ω) ⁻¹' A).indicator fun _ => (1 : ℝ)) P := (integrable_const _).indicator (hm x hA')
    have e3 : P[((fun ω => x +ᵥ ω) ⁻¹' A).indicator (fun _ => (1 : ℝ)) | invS P] =ᵐ[P]
        P[A.indicator (fun _ => (1 : ℝ)) | invS P] := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq invS_le i2 (fun s _ _ => integrable_condExp.integrableOn)
        (fun s hs _ => ?_) stronglyMeasurable_condExp.aestronglyMeasurable).symm
      rw [setIntegral_condExp invS_le i1 hs]
      have h5 : ∫ ω, (s.indicator (A.indicator fun _ => (1 : ℝ))) (x +ᵥ ω) ∂P
          = ∫ ω, (s.indicator (A.indicator fun _ => (1 : ℝ))) ω ∂P := by
        have h := (mp_vadd P x).map_eq
        conv_rhs => rw [← h]
        rw [integral_map (mp_vadd P x).measurable.aemeasurable (by rw [h]; exact i1.1.indicator hs.1)]
      rw [← integral_indicator hs.1, ← integral_indicator hs.1, ← h5]
      refine integral_congr_ae ?_
      filter_upwards [hs.2 x] with ω h
      have h' : A.indicator (fun _ => (1 : ℝ)) (x +ᵥ ω) = ((fun ω => x +ᵥ ω) ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω := rfl
      by_cases hω : ω ∈ s
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (h.2 hω), h']
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem fun h' => hω (h.1 h')]
    filter_upwards [e1, e2, e3] with ω g1 g2 g3
    have g4 : (comp P ω).real ((fun ω => x +ᵥ ω) ⁻¹' A) = (comp P ω).real A := g2.trans (g3.trans g1.symm)
    exact (measureReal_eq_measureReal_iff).1 g4
  filter_upwards [key] with ω h
  refine invariant_of_dense hD2 fun x hx => ?_
  have : IsFiniteMeasure ((comp P ω).map fun ω => x +ᵥ ω) := inferInstance
  refine ext_of_generate_finite 𝒞 h4 h2 (fun A hA => ?_) ?_
  · rw [Measure.map_apply (hm x) (h3 A hA)]; exact h x hx A hA
  · rw [Measure.map_apply (hm x) MeasurableSet.univ, Set.preimage_univ]

lemma norm_sq_L2 (u : Lp ℂ 2 P) : ‖u‖ ^ 2 = ∫ ω, ‖u ω‖ ^ 2 ∂P := by
  have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ((∫ ω, ‖u ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
    have : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← this, inner2, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h1

lemma small_of_sq {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → ℂ} (hu : AEStronglyMeasurable u μ)
    (hi : Integrable (fun ω => ‖u ω‖ ^ 2) μ) {ε : ℝ} (hε : 0 < ε) (h : ∫ ω, ‖u ω‖ ^ 2 ∂μ ≤ ε ^ 2) (B : Set Ω) :
    Integrable u μ ∧ ‖∫ ω in B, u ω ∂μ‖ ≤ ε := by
  have h1 : ∀ ω, ‖u ω‖ ≤ (ε + ‖u ω‖ ^ 2 / ε) / 2 := by
    intro ω
    have : (ε + ‖u ω‖ ^ 2 / ε) / 2 - ‖u ω‖ = (ε - ‖u ω‖) ^ 2 / (2 * ε) := by field_simp; ring
    have h2 : 0 ≤ (ε - ‖u ω‖) ^ 2 / (2 * ε) := by positivity
    linarith
  have hb : Integrable (fun ω => (ε + ‖u ω‖ ^ 2 / ε) / 2) μ := ((integrable_const ε).add (hi.div_const ε)).div_const 2
  have hui : Integrable u μ := hb.mono' hu (Eventually.of_forall h1)
  refine ⟨hui, ?_⟩
  calc ‖∫ ω in B, u ω ∂μ‖ ≤ ∫ ω in B, ‖u ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖u ω‖ ∂μ := setIntegral_le_integral hui.norm (Eventually.of_forall fun ω => norm_nonneg _)
    _ ≤ ∫ ω, (ε + ‖u ω‖ ^ 2 / ε) / 2 ∂μ := integral_mono hui.norm hb h1
    _ = (ε + (∫ ω, ‖u ω‖ ^ 2 ∂μ) / ε) / 2 := by
        rw [integral_div, integral_add (integrable_const ε) (hi.div_const ε), integral_div]; simp
    _ ≤ (ε + ε ^ 2 / ε) / 2 := by gcongr
    _ = ε := by field_simp; ring

/-- the mean ergodic theorem on the components -/
lemma comp_indep {A : Set Ω} (hA : MeasurableSet A) : ∀ᵐ ω ∂P, ∀ B : Set Ω, MeasurableSet B →
    (∀ x : ℂ, ∀ᵐ ω' ∂(comp P ω), (x +ᵥ ω' ∈ B ↔ ω' ∈ B)) →
    (comp P ω).real (A ∩ B) = (comp P ω).real A * (comp P ω).real B := by
  let G : Lp ℂ 2 P := indicatorConstLp 2 hA (measure_ne_top P A) (1 : ℂ)
  have hG : (G : Ω → ℂ) =ᵐ[P] A.indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn
  let h := (R2 P).atom 0 G
  let a : ℕ → Ω → ℂ := fun n ω => ∫ y, G (y +ᵥ ω) ∂(gam (n : ℝ))
  have c1 : (chr (0 : ℂ)) = fun _ => 1 := funext chr_zero_left
  have ha : ∀ n : ℕ, ((R2 P).op (gam (n : ℝ)) (chr 0) G : Ω → ℂ) =ᵐ[P] a n := by
    intro n
    have := op_coe (P := P) (ν := gam (n : ℝ)) (w := chr 0) (chr_integrable _ 0) G
    simpa only [c1, one_mul] using this
  have ham : ∀ n, StronglyMeasurable (a n) := fun n =>
    (meas_orbit (Lp.stronglyMeasurable G)).integral_prod_left'
  have hh : ∀ x : ℂ, ∀ᵐ ω ∂P, (h : Ω → ℂ) (x +ᵥ ω) = h ω := by
    intro x
    have h1 := R2_coe x h
    rw [(R2 P).atom_mem 0 G x, c1, map_one, one_smul] at h1
    filter_upwards [h1] with ω h2; rw [← h2]
  have hc := dis_const (Lp.stronglyMeasurable h).measurable hh
  -- squared distances on the components
  let d : ℕ → Ω → ℝ := fun n ω => ∫ ω', ‖a n ω' - h ω'‖ ^ 2 ∂(comp P ω)
  have hd1 : ∀ n, MemLp (fun ω => a n ω - h ω) 2 P := fun n =>
    ((Lp.memLp _).ae_eq (ha n)).sub (Lp.memLp h)
  have hd2 : ∀ n, Integrable (fun ω => ‖a n ω - h ω‖ ^ 2) P := fun n => (hd1 n).integrable_norm_pow (by norm_num)
  have hd3 : ∀ n, ∫ ω, d n ω ∂P = ‖(R2 P).op (gam (n : ℝ)) (chr 0) G - h‖ ^ 2 := by
    intro n
    rw [dis_integral (hd2 n), norm_sq_L2]
    refine integral_congr_ae ?_
    filter_upwards [ha n, Lp.coeFn_sub ((R2 P).op (gam (n : ℝ)) (chr 0) G) h] with ω g1 g2
    rw [g2, Pi.sub_apply, g1]
  have hd4 : Tendsto (fun n => ∫ ω, d n ω ∂P) atTop (𝓝 0) := by
    simp only [hd3]
    have h1 := ((R2 P).tendsto_atom 0 G).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).pow 2
    rw [zero_pow two_ne_zero] at h2
    exact h2
  have hd5 : ∀ n, Integrable (d n) P := fun n => dis_integral_integrable (hd2 n)
  have hd6 : ∀ n ω, 0 ≤ d n ω := fun n ω => integral_nonneg fun ω' => by positivity
  -- along a subsequence the distances tend to zero
  have hF : ∀ᵐ ω ∂P, ⨅ n, ENNReal.ofReal (d n ω) = 0 := by
    have hm : AEMeasurable (fun ω => ⨅ n, ENNReal.ofReal (d n ω)) P :=
      AEMeasurable.iInf fun n => (hd5 n).1.aemeasurable.ennreal_ofReal
    refine (lintegral_eq_zero_iff' hm).1 (le_antisymm ?_ bot_le)
    have h1 : Tendsto (fun n => ENNReal.ofReal (∫ ω, d n ω ∂P)) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp hd4
      rwa [ENNReal.ofReal_zero] at this
    refine ge_of_tendsto' h1 fun n => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hd5 n) (Eventually.of_forall (hd6 n))]
    exact lintegral_mono fun ω => iInf_le _ n
  have hint : ∀ᵐ ω ∂P, ∀ n, Integrable (fun ω => ‖a n ω - h ω‖ ^ 2) (comp P ω) :=
    ae_all_iff.2 fun n => dis_integrable (hd2 n)
  filter_upwards [comp_invariant (P := P), hc, hF, hint, dis_ae hG] with ω g1 g2 g3 g4 g5
  have hGi : Integrable (G : Ω → ℂ) (comp P ω) :=
    ((integrable_const (1 : ℂ)).indicator hA).congr (g5.mono fun _ h => h.symm)
  have key : ∀ B : Set Ω, MeasurableSet B → (∀ x : ℂ, ∀ᵐ ω' ∂(comp P ω), (x +ᵥ ω' ∈ B ↔ ω' ∈ B)) →
      ((comp P ω).real (A ∩ B) : ℂ) = (comp P ω).real B * h ω := by
    intro B hB hi
    have e1 : ∫ ω' in B, G ω' ∂(comp P ω) = ((comp P ω).real (A ∩ B) : ℂ) := by
      rw [integral_congr_ae (ae_restrict_of_ae g5), integral_indicator_const _ hA]
      simp [Measure.real, Measure.restrict_apply hA]
    have e2 : ∫ ω' in B, h ω' ∂(comp P ω) = ((comp P ω).real B : ℂ) * h ω := by
      rw [integral_congr_ae (ae_restrict_of_ae g2)]; simp [Measure.real]
    have hhi : Integrable (h : Ω → ℂ) (comp P ω) := (integrable_const (h ω)).congr (g2.mono fun _ h => h.symm)
    have h1 : ∀ ε : ℝ, 0 < ε → ‖((comp P ω).real (A ∩ B) : ℂ) - (comp P ω).real B * h ω‖ ≤ ε := by
      intro ε hε
      have h2 : (⨅ n, ENNReal.ofReal (d n ω)) < ENNReal.ofReal (ε ^ 2) := by
        rw [g3]; exact ENNReal.ofReal_pos.2 (by positivity)
      obtain ⟨n, hn⟩ := iInf_lt_iff.1 h2
      have h3 : d n ω ≤ ε ^ 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hn.le
      have hu : AEStronglyMeasurable (fun ω => a n ω - h ω) (comp P ω) :=
        ((ham n).sub (Lp.stronglyMeasurable h)).aestronglyMeasurable
      obtain ⟨h4, h5⟩ := small_of_sq hu (g4 n) hε h3 B
      have hai : Integrable (a n) (comp P ω) := by
        have := h4.add hhi
        refine this.congr (Eventually.of_forall fun ω' => ?_)
        simp
      rw [integral_sub hai.integrableOn hhi.integrableOn, e2] at h5
      have h6 := setIntegral_avg hB hi hGi (gam (n : ℝ))
      rw [e1] at h6
      rw [← h6]; exact h5
    have h2 := le_of_forall_pos_le_add fun ε hε => (h1 ε hε).trans (zero_add ε).ge
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  intro B hB hi
  have k1 := key B hB hi
  have k2 := key Set.univ MeasurableSet.univ fun x => by simp
  rw [Set.inter_univ, probReal_univ, ofReal_one, one_mul] at k2
  rw [← k2] at k1
  have k3 : (comp P ω).real (A ∩ B) = (comp P ω).real B * (comp P ω).real A := by exact_mod_cast k1
  rw [k3, mul_comm]

/-- **Ergodic decomposition**: almost every component is an ergodic invariant measure. -/
theorem comp_ergodic : ∀ᵐ ω ∂P, ErgodicVAdd ℂ Ω (comp P ω) := by
  obtain ⟨𝒞, h1, h2, h3, h4⟩ := exists_countable_pi (Ω := Ω)
  have key := (ae_ball_iff h1).2 fun A hA => comp_indep (P := P) (h3 A hA)
  filter_upwards [key, comp_invariant (P := P)] with ω g1 g2
  refine ⟨fun {B} hB hi => ?_⟩
  have hi' : ∀ x : ℂ, ∀ᵐ ω' ∂(comp P ω), (x +ᵥ ω' ∈ B ↔ ω' ∈ B) := fun x =>
    (hi x).mono fun ω' h => h
  have hfin : IsFiniteMeasure ((comp P ω B) • comp P ω) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact measure_lt_top _ _
  have e : (comp P ω).restrict B = (comp P ω B) • comp P ω := by
    refine ext_of_generate_finite 𝒞 h4 h2 (fun A hA => ?_) ?_
    · rw [Measure.restrict_apply (h3 A hA), Measure.smul_apply, smul_eq_mul]
      have h5 := g1 A hA B hB hi'
      rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul,
        ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at h5
      rw [h5, mul_comm]
    · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have h6 : comp P ω B = comp P ω B * comp P ω B := by
    have := congrArg (fun ρ : Measure Ω => ρ B) e
    simpa [Measure.smul_apply] using this
  refine eventuallyConst_set'.2 ?_
  rcases eq_or_ne (comp P ω B) 0 with h0 | h0
  · left; exact ae_eq_empty.2 h0
  · right
    have h7 : comp P ω B = 1 := by
      have h8 := measure_ne_top (comp P ω) B
      have h9 : comp P ω B * 1 = comp P ω B * comp P ω B := by rw [mul_one]; exact h6
      exact ((ENNReal.mul_right_inj h0 h8).1 h9).symm
    rw [ae_eq_univ, prob_compl_eq_zero_iff hB, h7]

end top
end Dodecagonal
