import Dodecagonal.Path

/-! # Reduction to ergodic fields on path space -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

section annih
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω]

/-- the average over the orbit with the Gaussian measure `gam r` -/
noncomputable def gavg (r : ℝ) (f : Ω → ℝ) (ω : Ω) : ℂ := ∫ y, (f (y +ᵥ ω) : ℂ) ∂(gam r)

/-- the values of `e^{-|k|²/2}` on the two circles -/
noncomputable def gA : ℝ := Real.exp (-(1 / 2))
noncomputable def gB : ℝ := Real.exp (-(q ^ 2 / 2))

/-- a combination of averages whose symbol vanishes exactly on the two circles -/
noncomputable def annih (f : Ω → ℝ) (ω : Ω) : ℂ :=
  gavg (√3) f ω - (gA + gB : ℝ) * gavg (√2) f ω + (gA * gB : ℝ) * gavg 1 f ω

/-- the symbol of `annih` -/
noncomputable def annS (k : ℂ) : ℝ :=
  Real.exp (-(‖k‖ ^ 2 / 2)) * (Real.exp (-(‖k‖ ^ 2 / 2)) - gA) * (Real.exp (-(‖k‖ ^ 2 / 2)) - gB)

lemma annS_eq (k : ℂ) : annS k = Real.exp (-((√3) ^ 2 * ‖k‖ ^ 2 / 2)) - (gA + gB) * Real.exp (-((√2) ^ 2 * ‖k‖ ^ 2 / 2))
    + gA * gB * Real.exp (-(1 ^ 2 * ‖k‖ ^ 2 / 2)) := by
  have e3 : Real.exp (-((√3) ^ 2 * ‖k‖ ^ 2 / 2)) = Real.exp (-(‖k‖ ^ 2 / 2)) ^ 3 := by
    rw [← Real.exp_nat_mul, Real.sq_sqrt (by norm_num)]; congr 1; push_cast; ring
  have e2 : Real.exp (-((√2) ^ 2 * ‖k‖ ^ 2 / 2)) = Real.exp (-(‖k‖ ^ 2 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul, Real.sq_sqrt (by norm_num)]; congr 1; push_cast; ring
  rw [annS, e3, e2, one_pow, one_mul]; ring

lemma annS_eq_zero (k : ℂ) : annS k = 0 ↔ k ∈ Kset := by
  have h0 := (Real.exp_pos (-(‖k‖ ^ 2 / 2))).ne'
  rw [annS, mul_eq_zero, mul_eq_zero, or_iff_right h0, sub_eq_zero, sub_eq_zero, gA, gB, Real.exp_eq_exp, Real.exp_eq_exp]
  change _ ↔ ‖k‖ = 1 ∨ ‖k‖ = q
  constructor
  · rintro (h | h)
    · left; exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)
    · right; exact (sq_eq_sq₀ (norm_nonneg _) q_pos.le).1 (by linarith)
  · rintro (h | h) <;> rw [h]
    · left; norm_num
    · right; rfl

variable [MeasurableVAdd₂ ℂ Ω] {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

lemma op_gavg (hf : MemLp f 4 P) (r : ℝ) :
    ((R2 P).op (gam r) (fun _ => 1) (incl P (toL4 hf)) : Ω → ℂ) =ᵐ[P] gavg r f := by
  have h1 : ∀ᵐ ω ∂P, (incl P (toL4 hf) : Ω → ℂ) ω = f ω := by
    filter_upwards [incl_coe (toL4 hf), toL4_coe hf] with ω g1 g2; rw [g1, g2]
  filter_upwards [op_coe (P := P) (ν := gam r) (integrable_const (1 : ℂ)) (incl P (toL4 hf)), ae_orbit h1 (gam r)] with ω g1 g2
  rw [g1, gavg]
  refine integral_congr_ae ?_
  filter_upwards [g2] with y g3
  rw [one_mul, g3]

lemma gsp (hf : MemLp f 4 P) (r : ℝ) : (R2 P).op (gam r) (fun _ => 1) (incl P (toL4 hf))
    = (R2 P).sp (incl P (toL4 hf)) fun k => (Real.exp (-(r ^ 2 * ‖k‖ ^ 2 / 2)) : ℝ) := by
  rw [(R2 P).op_eq_sp (integrable_const 1)]
  congr 1; funext k; exact ft_gam r k

lemma gsp_memLp (F : Lp ℂ 2 P) (r : ℝ) :
    MemLp (fun k : ℂ => ((Real.exp (-(r ^ 2 * ‖k‖ ^ 2 / 2)) : ℝ) : ℂ)) 2 ((R2 P).spec F) := by
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (Eventually.of_forall fun k => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have : 0 ≤ r ^ 2 * ‖k‖ ^ 2 / 2 := by positivity
  linarith

lemma annS_memLp (F : Lp ℂ 2 P) : MemLp (fun k : ℂ => (annS k : ℂ)) 2 ((R2 P).spec F) := by
  have h := ((gsp_memLp F (√3)).sub ((gsp_memLp F (√2)).const_mul ((gA + gB : ℝ) : ℂ))).add
    ((gsp_memLp F 1).const_mul ((gA * gB : ℝ) : ℂ))
  refine h.ae_eq (Eventually.of_forall fun k => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [annS_eq]; push_cast; ring

lemma annih_sp (hf : MemLp f 4 P) :
    ((R2 P).sp (incl P (toL4 hf)) (fun k => (annS k : ℂ)) : Ω → ℂ) =ᵐ[P] annih f := by
  set F := incl P (toL4 hf) with hF
  have e : (R2 P).sp F (fun k => (annS k : ℂ)) = (R2 P).op (gam (√3)) (fun _ => 1) F
      - ((gA + gB : ℝ) : ℂ) • (R2 P).op (gam (√2)) (fun _ => 1) F + ((gA * gB : ℝ) : ℂ) • (R2 P).op (gam 1) (fun _ => 1) F := by
    have m1 := gsp_memLp F (√3)
    have m2 := (gsp_memLp F (√2)).const_mul ((gA + gB : ℝ) : ℂ)
    have m3 := (gsp_memLp F 1).const_mul ((gA * gB : ℝ) : ℂ)
    have m4 : MemLp (fun k : ℂ => ((Real.exp (-((√3) ^ 2 * ‖k‖ ^ 2 / 2)) : ℝ) : ℂ)
      - ((gA + gB : ℝ) : ℂ) * ((Real.exp (-((√2) ^ 2 * ‖k‖ ^ 2 / 2)) : ℝ) : ℂ)) 2 ((R2 P).spec F) := m1.sub m2
    rw [hF, gsp, gsp, gsp, ← hF, ← (R2 P).sp_smul (gsp_memLp F _), ← (R2 P).sp_smul (gsp_memLp F _),
      ← (R2 P).sp_sub m1 m2, ← (R2 P).sp_add m4 m3]
    congr 1; funext k; rw [annS_eq]; push_cast; ring
  rw [e]
  filter_upwards [op_gavg hf (√3), op_gavg hf (√2), op_gavg hf 1,
    Lp.coeFn_add ((R2 P).op (gam (√3)) (fun _ => 1) F - ((gA + gB : ℝ) : ℂ) • (R2 P).op (gam (√2)) (fun _ => 1) F)
      (((gA * gB : ℝ) : ℂ) • (R2 P).op (gam 1) (fun _ => 1) F),
    Lp.coeFn_sub ((R2 P).op (gam (√3)) (fun _ => 1) F) (((gA + gB : ℝ) : ℂ) • (R2 P).op (gam (√2)) (fun _ => 1) F),
    Lp.coeFn_smul ((gA + gB : ℝ) : ℂ) ((R2 P).op (gam (√2)) (fun _ => 1) F),
    Lp.coeFn_smul ((gA * gB : ℝ) : ℂ) ((R2 P).op (gam 1) (fun _ => 1) F)] with ω g1 g2 g3 g4 g5 g6 g7
  rw [g4, Pi.add_apply, g5, Pi.sub_apply, g6, g7, Pi.smul_apply, Pi.smul_apply, g1, g2, g3]; rfl

/-- `Lφ = 0` as an almost sure property of the sample functions -/
theorem sharp_iff_annih (hf : MemLp f 4 P) : SharpField P f ↔ ∀ᵐ ω ∂P, annih f ω = 0 := by
  rw [sharp_iff hf]
  have h1 := annih_sp hf
  have h2 := (R2 P).norm_sp_sq (annS_memLp (incl P (toL4 hf)))
  have h3 : (∀ᵐ ω ∂P, annih f ω = 0) ↔ (R2 P).sp (incl P (toL4 hf)) (fun k => (annS k : ℂ)) = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    constructor
    · intro h; filter_upwards [h, h1] with ω g1 g2; rw [g2, g1]; rfl
    · intro h; filter_upwards [h, h1] with ω g1 g2; rw [← g2, g1]; rfl
  rw [h3, ← norm_eq_zero, ← sq_eq_zero_iff, h2,
    integral_eq_zero_iff_of_nonneg (fun k => by positivity) ((annS_memLp _).integrable_norm_pow (by norm_num))]
  refine eventually_congr (Eventually.of_forall fun k => ?_)
  rw [← annS_eq_zero]
  simp

lemma sharp_elastic (hf : MemLp f 4 P) (hs : SharpField P f) : Elastic hf := by
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ((1 + 4 ^ 2) ^ 2) ?_
  have h : ∀ᵐ k ∂((R2 P).spec (incl P (toL4 hf))), k ∈ Kset := (sharp_iff hf).1 hs
  filter_upwards [h] with k hk
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have := norm_le_four hk
  gcongr

end annih

/-! ### Transfer along factor maps -/
section transfer
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableSpace Ω'] [AddAction ℂ Ω']
  {P : Measure Ω} {Φ : Ω → Ω'} (hΦ : Measurable Φ) (he : ∀ (x : ℂ) (ω : Ω), Φ (x +ᵥ ω) = x +ᵥ Φ ω)
  {f : Ω → ℝ} {f' : Ω' → ℝ} (hf' : Measurable f') (h : ∀ᵐ ω ∂P, f ω = f' (Φ ω))
include hΦ

lemma map_prob [IsProbabilityMeasure P] : IsProbabilityMeasure (P.map Φ) :=
  ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

include he in
lemma map_inv [MeasurableVAdd₂ ℂ Ω] [MeasurableVAdd₂ ℂ Ω'] [VAddInvariantMeasure ℂ Ω P] : VAddInvariantMeasure ℂ Ω' (P.map Φ) := by
  refine ⟨fun x s hs => ?_⟩
  have hs' : MeasurableSet ((fun ω : Ω' => x +ᵥ ω) ⁻¹' s) := (measurable_const_vadd x) hs
  rw [Measure.map_apply hΦ hs', Measure.map_apply hΦ hs]
  have e : Φ ⁻¹' ((fun ω : Ω' => x +ᵥ ω) ⁻¹' s) = (fun ω => x +ᵥ ω) ⁻¹' (Φ ⁻¹' s) := by
    ext ω; simp only [Set.mem_preimage, he]
  rw [e]
  exact (mp_vadd P x).measure_preimage (hΦ hs).nullMeasurableSet

include hf' h

lemma map_memLp {p : ℝ≥0∞} (hf : MemLp f p P) : MemLp f' p (P.map Φ) :=
  (memLp_map_measure_iff hf'.aestronglyMeasurable hΦ.aemeasurable).2 (hf.ae_eq h)

lemma map_integral {g : ℝ → ℝ} (hg : Measurable g) : ∫ ω', g (f' ω') ∂(P.map Φ) = ∫ ω, g (f ω) ∂P := by
  refine (integral_map hΦ.aemeasurable (hg.comp hf').aestronglyMeasurable).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [h] with ω h; rw [h]; rfl

lemma map_energy (r : ℝ) : energyF (P.map Φ) r f' = energyF P r f :=
  map_integral hΦ hf' h (g := fun s => r * s ^ 2 - s ^ 3 + s ^ 4) (by fun_prop)

include he in
lemma map_spectral [MeasurableVAdd₂ ℂ Ω] [MeasurableVAdd₂ ℂ Ω'] [VAddInvariantMeasure ℂ Ω P] {μ : Measure ℂ} :
    IsSpectral (P.map Φ) f' μ ↔ IsSpectral P f μ := by
  have key : ∀ x : ℂ, ∫ ω', f' ω' * f' (x +ᵥ ω') ∂(P.map Φ) = ∫ ω, f ω * f (x +ᵥ ω) ∂P := by
    intro x
    have hm : Measurable fun ω' => f' ω' * f' (x +ᵥ ω') := hf'.mul (hf'.comp (measurable_const_vadd x))
    rw [integral_map hΦ.aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [h, ae_shift P x h] with ω g1 g2
    rw [g1, g2, he]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun x => by rw [h2, key]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun x => by rw [h2, key]⟩

include he in
lemma map_sharp [MeasurableVAdd₂ ℂ Ω] [MeasurableVAdd₂ ℂ Ω'] [VAddInvariantMeasure ℂ Ω P] :
    SharpField (P.map Φ) f' ↔ SharpField P f :=
  exists_congr fun μ => and_congr_left fun _ => map_spectral hΦ he hf' h

end transfer

/-! ### Components -/
section components
variable {Ω : Type*} [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [AddAction ℂ Ω]
  [MeasurableVAdd₂ ℂ Ω] [ContinuousVAdd ℂ Ω] {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
  {f : Ω → ℝ}

lemma comp_memLp (hm : Measurable f) (hf : MemLp f 4 P) : ∀ᵐ ω ∂P, MemLp f 4 (comp P ω) := by
  filter_upwards [dis_integrable (int4 hf)] with ω h
  have h1 : Integrable (fun ω => ‖f ω‖ ^ (4 : ℕ)) (comp P ω) := by
    refine h.congr (Eventually.of_forall fun ω' => ?_)
    simp only [Real.norm_eq_abs]; exact (Even.pow_abs (by decide) _).symm
  have h2 := (integrable_norm_rpow_iff (p := 4) (hm.aestronglyMeasurable (μ := comp P ω)) (by norm_num) (by norm_num)).1
  refine h2 (h1.congr (Eventually.of_forall fun ω' => ?_))
  simp only
  rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by simp, Real.rpow_natCast]

lemma comp_energy (hf : MemLp f 4 P) (r : ℝ) :
    Integrable (fun ω => energyF (comp P ω) r f) P ∧ ∫ ω, energyF (comp P ω) r f ∂P = energyF P r f := by
  have h : Integrable (fun ω => r * f ω ^ 2 - f ω ^ 3 + f ω ^ 4) P := (((int2 hf).const_mul r).sub (int3 hf)).add (int4 hf)
  exact ⟨dis_integral_integrable h, dis_integral h⟩

lemma comp_sharp (hm : Measurable f) (hf : MemLp f 4 P) (hs : SharpField P f) : ∀ᵐ ω ∂P, SharpField (comp P ω) f := by
  filter_upwards [comp_memLp hm hf, comp_invariant (P := P), dis_ae ((sharp_iff_annih hf).1 hs)] with ω g1 g2 g3
  exact (sharp_iff_annih g1).2 g3

/-- a set which is null for almost all components is null -/
lemma null_of_comp {N : Set Ω} (hN : MeasurableSet N) (h : ∀ᵐ ω ∂P, comp P ω N = 0) : P N = 0 := by
  have h1 := dis_integral (P := P) (g := N.indicator fun _ => (1 : ℝ)) ((integrable_const _).indicator hN)
  rw [integral_indicator_const _ hN, smul_eq_mul, mul_one] at h1
  have h2 : ∫ ω, ∫ ω', N.indicator (fun _ => (1 : ℝ)) ω' ∂(comp P ω) ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => 0)]
    · simp
    · filter_upwards [h] with ω g
      rw [integral_indicator_const _ hN, measureReal_def, g]; simp
  rw [h2] at h1
  exact (measureReal_eq_zero_iff).1 h1.symm

end components
end Dodecagonal
