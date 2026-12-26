import Dodecagonal.Vdc

/-! # Averages of products along planes -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- `z ↦ (U_{κz} b)(U_z c)` -/
noncomputable def prodw (κ : ℂ) (b c : Lp ℂ 4 P) (z : ℂ) : Lp ℂ 2 P :=
  mul4 P ((R4 P).U (κ * z) b) ((R4 P).U z c)

lemma bilin_continuous {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (M : X →L[ℂ] Y →L[ℂ] Z) {f : ℂ → X} {g : ℂ → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => M (f z) (g z) := (M.continuous.comp hf).clm_apply hg

lemma prodw_continuous (κ : ℂ) (b c : Lp ℂ 4 P) : Continuous (prodw κ b c) := by
  have h1 : Continuous fun z : ℂ => (R4 P).U (κ * z) b :=
    ((R4 P).cont' b).comp (continuous_const.mul continuous_id)
  exact bilin_continuous (mul4 P) h1 ((R4 P).cont' c)

lemma prodw_norm (κ : ℂ) (b c : Lp ℂ 4 P) (z : ℂ) : ‖prodw κ b c z‖ ≤ ‖b‖ * ‖c‖ := by
  refine (mul4_norm_le _ _).trans ?_
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map]

/-- the Gaussian average of `z ↦ (U_{κz} b)(U_z c)` -/
noncomputable def avgw (κ : ℂ) (b c : Lp ℂ 4 P) (r : ℝ) : Lp ℂ 2 P := ∫ z, prodw κ b c z ∂(gam r)

lemma inner_prodw (κ : ℂ) (b c : Lp ℂ 4 P) (x y z : ℂ) :
    ⟪prodw κ b c (z + x), prodw κ b c (z + y)⟫_ℂ
      = ⟪mul4 P ((R4 P).U (κ * x) b) (star ((R4 P).U (κ * y) b)),
          (R2 P).U ((1 - κ) * z) (mul4 P (star ((R4 P).U x c)) ((R4 P).U y c))⟫_ℂ := by
  have h : ∀ x, prodw κ b c (z + x)
      = mul4 P ((R4 P).U (κ * z) ((R4 P).U (κ * x) b)) ((R4 P).U z ((R4 P).U x c)) := by
    intro x; rw [prodw, mul_add, (R4 P).add', (R4 P).add']
  rw [h, h, inner_mul_mul, ← R4_star (κ * z), ← R4_star z, ← mul4_equiv, ← mul4_equiv]
  have e : ∀ g : Lp ℂ 2 P, (R2 P).U z g = (R2 P).U (κ * z) ((R2 P).U ((1 - κ) * z) g) := by
    intro g; rw [← (R2 P).add']; congr 2; ring
  rw [e, LinearIsometry.inner_map_map]

section ergodic
variable [ErgodicVAdd ℂ Ω P]

lemma inner_const (B : Lp ℂ 2 P) (e : ℂ) :
    ⟪B, Lp.const 2 P e⟫_ℂ = (starRingEnd ℂ) (∫ ω, B ω ∂P) * e := by
  rw [inner2, ← integral_conj, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 P e] with ω h
  rw [h]; rfl

lemma integral_mul_star (b b' : Lp ℂ 4 P) :
    (starRingEnd ℂ) (∫ ω, mul4 P b (star b') ω ∂P) = ⟪incl P b, incl P b'⟫_ℂ := by
  rw [← integral_conj, inner2]
  refine integral_congr_ae ?_
  filter_upwards [mul4_coe b (star b'), star_coe b', incl_coe b, incl_coe b'] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4]; simp only [map_mul, Complex.conj_conj]

lemma integral_star_mul (b b' : Lp ℂ 4 P) :
    ∫ ω, mul4 P (star b) b' ω ∂P = ⟪incl P b, incl P b'⟫_ℂ := by
  rw [inner2]
  refine integral_congr_ae ?_
  filter_upwards [mul4_coe (star b) b', star_coe b, incl_coe b, incl_coe b'] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4]

lemma corr_incl (b : Lp ℂ 4 P) (x y : ℂ) :
    ⟪incl P ((R4 P).U x b), incl P ((R4 P).U y b)⟫_ℂ = charFun ((R2 P).spec (incl P b)) (y - x) := by
  rw [← incl_equiv, ← incl_equiv, (R2 P).inner_U, (R2 P).charFun_spec]

/-- averages of correlations decouple -/
lemma corr_limit {κ : ℂ} (hκ : κ ≠ 1) (b c : Lp ℂ 4 P) (x y : ℂ) :
    Tendsto (fun M : ℝ => ∫ z, ⟪prodw κ b c (z + x), prodw κ b c (z + y)⟫_ℂ ∂(gam M)) atTop
      (𝓝 (charFun ((R2 P).spec (incl P b)) (κ * (y - x)) * charFun ((R2 P).spec (incl P c)) (y - x))) := by
  simp only [inner_prodw]
  set B := mul4 P ((R4 P).U (κ * x) b) (star ((R4 P).U (κ * y) b)) with hB
  set C := mul4 P (star ((R4 P).U x c)) ((R4 P).U y c) with hC
  have h1 : ∀ M : ℝ, ∫ z, ⟪B, (R2 P).U ((1 - κ) * z) C⟫_ℂ ∂(gam M)
      = ⟪B, (R2 P).op (gam (‖1 - κ‖ * M)) (chr 0) C⟫_ℂ := by
    intro M
    have hc := (R2 P).cont' C
    rw [← gam_map_mul, Rep.op, integral_map (by fun_prop)
      (by simp only [chr_zero_left, one_smul]; exact hc.aestronglyMeasurable), ← integral_inner]
    · simp only [chr_zero_left, one_smul]
    · simp only [chr_zero_left, one_smul]
      exact bdd_integrable (B := ‖C‖) (hc.comp (by fun_prop)) fun z => by
        rw [LinearIsometry.norm_map]
  simp only [h1]
  have h2 : Tendsto (fun M : ℝ => ‖1 - κ‖ * M) atTop atTop :=
    tendsto_id.const_mul_atTop (norm_pos_iff.2 (sub_ne_zero.2 hκ.symm))
  have h3 := (tendsto_const_nhds (x := B)).inner (𝕜 := ℂ) (((R2 P).tendsto_atom 0 C).comp h2)
  rw [atom_zero, inner_const, hB, hC, integral_mul_star, integral_star_mul, corr_incl, corr_incl,
    ← mul_sub] at h3
  exact h3

/-- Van der Corput's inequality: the averages of `(U_{κz} b)(U_z c)` are controlled by the averages of the product
of the two correlation functions. -/
theorem vdc_bound_gen {κ : ℂ} (h1 : κ ≠ 1) (b c : Lp ℂ 4 P) {Λ : ℝ}
    (hΛ : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, (∫ t, charFun ((R2 P).spec (incl P b)) (κ * t)
      * charFun ((R2 P).spec (incl P c)) t ∂(gam s)).re ≤ Λ + ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ‖avgw κ b c r‖ ^ 2 ≤ Λ + ε := by
  -- choose the inner scale
  obtain ⟨s, hs0, hs⟩ := ((eventually_ge_atTop (0:ℝ)).and (hΛ (ε / 2) (half_pos hε))).exists
  let h : ℝ := s / Real.sqrt 2
  have hh : Real.sqrt (h ^ 2 + h ^ 2) = s := by
    have : h ^ 2 + h ^ 2 = s ^ 2 := by
      simp only [h, div_pow]; rw [Real.sq_sqrt (by norm_num)]; ring
    rw [this, Real.sqrt_sq hs0]
  let Φ : ℂ × ℂ → ℂ := fun p => charFun ((R2 P).spec (incl P b)) (κ * (p.2 - p.1))
    * charFun ((R2 P).spec (incl P c)) (p.2 - p.1)
  have hcb : ∀ f : Lp ℂ 2 P, Continuous (charFun ((R2 P).spec f)) := fun f => by
    have : charFun ((R2 P).spec f) = fun x => ⟪f, (R2 P).U x f⟫_ℂ := funext ((R2 P).charFun_spec f)
    rw [this]; exact (R2 P).corr_continuous f
  have e1 : ∫ p, Φ p ∂((gam h).prod (gam h))
      = ∫ t, charFun ((R2 P).spec (incl P b)) (κ * t) * charFun ((R2 P).spec (incl P c)) t ∂(gam s) := by
    rw [← hh, ← gam_diff, integral_map (by fun_prop)]
    have h3 := hcb (incl P b)
    have h4 := hcb (incl P c)
    apply Continuous.aestronglyMeasurable
    exact (h3.comp (by fun_prop)).mul h4
  have lim : Tendsto (fun M : ℝ => ∫ p : ℂ × ℂ,
      (∫ z, ⟪prodw κ b c (z + p.1), prodw κ b c (z + p.2)⟫_ℂ ∂(gam M)) ∂((gam h).prod (gam h)))
      atTop (𝓝 (∫ p, Φ p ∂((gam h).prod (gam h)))) := by
    have hw := prodw_continuous κ b c
    have hB0 : 0 ≤ ‖b‖ * ‖c‖ := by positivity
    have hb : ∀ x y z, ‖⟪prodw κ b c (z + x), prodw κ b c (z + y)⟫_ℂ‖ ≤ (‖b‖ * ‖c‖) * (‖b‖ * ‖c‖) :=
      fun x y z => (norm_inner_le_norm _ _).trans
        (mul_le_mul (prodw_norm _ _ _ _) (prodw_norm _ _ _ _) (norm_nonneg _) hB0)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (‖b‖ * ‖c‖) * (‖b‖ * ‖c‖))
      (Eventually.of_forall fun M => ?_)
      (Eventually.of_forall fun M => Eventually.of_forall fun p => ?_) (integrable_const _)
      (Eventually.of_forall fun p => corr_limit h1 b c p.1 p.2)
    · apply Continuous.aestronglyMeasurable
      refine continuous_of_dominated (bound := fun _ => (‖b‖ * ‖c‖) * (‖b‖ * ‖c‖)) (fun p => ?_)
        (fun p => Eventually.of_forall fun z => hb _ _ _) (integrable_const _)
        (Eventually.of_forall fun z => by fun_prop)
      apply Continuous.aestronglyMeasurable; fun_prop
    · refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => hb _ _ z)).trans ?_
      simp
  rw [e1] at lim
  have lim2 := (Complex.continuous_re.tendsto _).comp lim
  have ev := lim2.eventually (gt_mem_nhds (show _ < Λ + ε by linarith))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ev
  filter_upwards [eventually_ge_atTop (Real.sqrt (M₀ ^ 2 + h ^ 2))] with r hr
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr
  have hr2 : M₀ ^ 2 + h ^ 2 ≤ r ^ 2 := (Real.sqrt_le_left hr0).1 hr
  let M := Real.sqrt (r ^ 2 - h ^ 2)
  have hM : M₀ ≤ M := by
    apply Real.le_sqrt_of_sq_le; linarith
  have hMr : Real.sqrt (M ^ 2 + h ^ 2) = r := by
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg M₀]), sub_add_cancel, Real.sqrt_sq hr0]
  have key := vdc_ineq (prodw_continuous κ b c) (prodw_norm κ b c) M h
  rw [hMr] at key
  exact key.trans (hM₀ M hM).le

/-- If `b` has only small atoms, then the averages of `(U_{κz} b)(U_z c)` are small. -/
theorem vdc_bound {κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1) (b c : Lp ℂ 4 P) {δ : ℝ}
    (hδ : ∀ k, ((R2 P).spec (incl P b)).real {k} ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ‖avgw κ b c r‖ ^ 2 ≤ δ * ‖incl P c‖ ^ 2 + ε := by
  refine vdc_bound_gen h1 b c (fun ε hε => ?_) hε
  have hν : ((R2 P).spec (incl P c)).real Set.univ = ‖incl P c‖ ^ 2 := (R2 P).spec_univ _
  rw [← hν]; exact wiener h0 hδ hε

end ergodic
end Dodecagonal
