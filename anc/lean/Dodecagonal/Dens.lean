import Dodecagonal.Mult

/-! # Exponentials on finite dimensional spaces

Uniqueness of Fourier transforms and density of exponential sums in `L²` of a finite measure, for a space `E` with a nondegenerate
continuous bilinear form (used for `ℂ × ℂ` and `Fin 4 → ℂ`). -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]

/-- a continuous nondegenerate bilinear form -/
structure NForm (L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop where
  cont : Continuous fun p : E × E => L p.1 p.2
  nondeg : ∀ v ≠ 0, L v ≠ 0

variable {L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {μ ν : Measure E}

/-- the exponential `k ↦ e^{i L(k, x)}` -/
noncomputable def gx (L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x k : E) : ℂ := cexp ((L k x : ℂ) * I)

lemma gx_norm (x k : E) : ‖gx L x k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma gx_cont (h : NForm L) (x : E) : Continuous (gx L x) := by
  have : Continuous fun k => L k x := h.cont.comp (continuous_id.prodMk continuous_const)
  unfold gx; fun_prop
lemma gx_neg (x k : E) : gx L (-x) k = (starRingEnd ℂ) (gx L x k) := by
  rw [gx, gx, ← Complex.exp_conj, map_neg, map_mul, conj_ofReal, conj_I]; congr 1; push_cast; ring
lemma gx_add (x y k : E) : gx L (x + y) k = gx L x k * gx L y k := by
  rw [gx, gx, gx, ← Complex.exp_add, map_add]; congr 1; push_cast; ring

theorem ext_gx (h : NForm L) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : ∀ x, ∫ k, gx L x k ∂μ = ∫ k, gx L x k ∂ν) : μ = ν := by
  refine ext_of_integral_char_eq (e := Real.probChar) Real.continuous_probChar Real.probChar_ne_one h.nondeg h.cont fun w => ?_
  have e1 : ∀ v, BoundedContinuousFunction.char Real.continuous_probChar h.cont w v = gx L w v := by
    intro v
    rw [BoundedContinuousFunction.char_apply, Real.probChar_apply]; rfl
  simp only [e1]; exact e w

lemma gx_memLp (h : NForm L) [IsFiniteMeasure μ] (x : E) : MemLp (gx L x) 2 μ :=
  MemLp.of_bound (gx_cont h x).aestronglyMeasurable 1 (Eventually.of_forall fun k => (gx_norm x k).le)

lemma real_zero' (hL : NForm L) [IsFiniteMeasure μ] {u : E → ℝ} (hu : Integrable u μ) (h : ∀ x, ∫ k, gx L x k * (u k : ℂ) ∂μ = 0) :
    u =ᵐ[μ] 0 := by
  have hf : ∀ v : E → ℝ, Integrable v μ → IsFiniteMeasure (μ.withDensity fun k => ENNReal.ofReal (v k)) :=
    fun v hv => isFiniteMeasure_withDensity_ofReal hv.2
  have h1 := hf u hu
  have h2 := hf (-u) hu.neg
  have key : ∀ v : E → ℝ, Integrable v μ → ∀ x,
      ∫ k, gx L x k ∂(μ.withDensity fun k => ENNReal.ofReal (v k)) = ∫ k, gx L x k * ((max (v k) 0 : ℝ) : ℂ) ∂μ := by
    intro v hv x
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (hv.1.aemeasurable.ennreal_ofReal) (Eventually.of_forall fun k => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [ENNReal.toReal_ofReal', Complex.real_smul]
    rw [mul_comm]
  have hint : ∀ v : E → ℝ, Integrable v μ → ∀ x, Integrable (fun k => gx L x k * ((max (v k) 0 : ℝ) : ℂ)) μ := by
    intro v hv x
    have h3 : Integrable (fun k => ((max (v k) 0 : ℝ) : ℂ)) μ := (hv.pos_part).ofReal
    exact h3.bdd_mul (c := 1) (gx_cont hL x).aestronglyMeasurable (Eventually.of_forall fun k => (gx_norm x k).le)
  have e : (μ.withDensity fun k => ENNReal.ofReal (u k)) = μ.withDensity fun k => ENNReal.ofReal ((-u) k) := by
    refine ext_gx hL fun x => ?_
    rw [key u hu, key (-u) hu.neg, ← sub_eq_zero, ← integral_sub (hint u hu x) (hint (-u) hu.neg x), ← h x]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [Pi.neg_apply]
    rw [← mul_sub, ← ofReal_sub]
    congr 2
    rcases le_total (u k) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have e2 := (withDensity_eq_iff hu.1.aemeasurable.ennreal_ofReal hu.neg.1.aemeasurable.ennreal_ofReal
    (by rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]; exact measure_ne_top _ _)).1 e
  filter_upwards [e2] with k hk
  simp only [Pi.neg_apply] at hk
  rcases le_total (u k) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h] at hk
    have := ENNReal.ofReal_eq_zero.1 hk.symm
    show u k = 0; linarith
  · rw [ENNReal.ofReal_of_nonpos (show -u k ≤ 0 by linarith)] at hk
    have := ENNReal.ofReal_eq_zero.1 hk
    show u k = 0; linarith

lemma complex_zero' (hL : NForm L) [IsFiniteMeasure μ] {g : E → ℂ} (hg : Integrable g μ) (h : ∀ x, ∫ k, gx L x k * g k ∂μ = 0) : g =ᵐ[μ] 0 := by
  have hg' : Integrable (fun k => (starRingEnd ℂ) (g k)) μ := by
    refine hg.congr' ?_ ?_
    · exact Complex.continuous_conj.comp_aestronglyMeasurable hg.1
    · exact Eventually.of_forall fun k => (RCLike.norm_conj _).symm
  have h' : ∀ x, ∫ k, gx L x k * (starRingEnd ℂ) (g k) ∂μ = 0 := by
    intro x
    have := congrArg (starRingEnd ℂ) (h (-x))
    rw [← integral_conj, map_zero] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [gx_neg, map_mul, Complex.conj_conj]
  have hb : ∀ {v : E → ℂ}, Integrable v μ → ∀ x, Integrable (fun k => gx L x k * v k) μ := fun hv x =>
    hv.bdd_mul (c := 1) (gx_cont hL x).aestronglyMeasurable (Eventually.of_forall fun k => (gx_norm x k).le)
  have r1 : (fun k => (g k).re) =ᵐ[μ] 0 := by
    refine real_zero' hL hg.re fun x => ?_
    have e : ∀ k, gx L x k * (((g k).re : ℝ) : ℂ) = (1/2) * (gx L x k * g k) + (1/2) * (gx L x k * (starRingEnd ℂ) (g k)) := by
      intro k; rw [Complex.re_eq_add_conj]; ring
    simp only [e]
    rw [integral_add ((hb hg x).const_mul _) ((hb hg' x).const_mul _), integral_const_mul,
      integral_const_mul, h, h']; simp
  have r2 : (fun k => (g k).im) =ᵐ[μ] 0 := by
    refine real_zero' hL hg.im fun x => ?_
    have e : ∀ k, gx L x k * (((g k).im : ℝ) : ℂ) = (1/(2*I)) * (gx L x k * g k) - (1/(2*I)) * (gx L x k * (starRingEnd ℂ) (g k)) := by
      intro k; rw [Complex.im_eq_sub_conj]; ring
    simp only [e]
    rw [integral_sub ((hb hg x).const_mul _) ((hb hg' x).const_mul _), integral_const_mul,
      integral_const_mul, h, h']; simp
  filter_upwards [r1, r2] with k h1 h2
  exact Complex.ext h1 h2

/-- exponential sums -/
noncomputable def gtr (L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (c : E →₀ ℂ) (k : E) : ℂ := c.sum fun x a => a * gx L x k

lemma gtr_cont (h : NForm L) (c : E →₀ ℂ) : Continuous (gtr L c) := by
  unfold gtr Finsupp.sum
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (gx_cont h x)
lemma gtr_bdd (c : E →₀ ℂ) (k : E) : ‖gtr L c k‖ ≤ ∑ x ∈ c.support, ‖c x‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul, gx_norm, mul_one]
lemma gtr_memLp (h : NForm L) [IsFiniteMeasure μ] (c : E →₀ ℂ) : MemLp (gtr L c) 2 μ :=
  MemLp.of_bound (gtr_cont h c).aestronglyMeasurable _ (Eventually.of_forall fun k => gtr_bdd c k)

theorem gtr_dense (hL : NForm L) [IsFiniteMeasure μ] {m : E → ℂ} (h : MemLp m 2 μ) :
    ∃ c : ℕ → E →₀ ℂ, Tendsto (fun n => eLpNorm (fun k => gtr L (c n) k - m k) 2 μ) atTop (𝓝 0) := by
  let ex' : (E →₀ ℂ) →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun c => (gtr_memLp hL c).toLp (gtr L c)
      map_add' := fun c d => by
        rw [← MemLp.toLp_add]
        exact (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall fun k => by
          simp only [gtr, Pi.add_apply]; rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)])
      map_smul' := fun a c => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall fun k => ?_)
        simp only [gtr, Pi.smul_apply, smul_eq_mul]
        rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
        exact Finsupp.sum_congr fun x _ => by ring }
  have h1 : (LinearMap.range ex').topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    rw [Submodule.mem_orthogonal] at hg
    have h2 : (g : E → ℂ) =ᵐ[μ] 0 := by
      refine complex_zero' hL ((Lp.memLp g).integrable (by norm_num)) fun x => ?_
      have h3 := hg ((gtr_memLp hL (Finsupp.single (-x) 1)).toLp _) ⟨Finsupp.single (-x) 1, rfl⟩
      rw [L2.inner_def] at h3
      rw [← h3]
      refine integral_congr_ae ?_
      filter_upwards [(gtr_memLp (μ := μ) hL (Finsupp.single (-x) 1)).coeFn_toLp] with k hk
      rw [hk, gtr, Finsupp.sum_single_index (by simp), one_mul, gx_neg]
      simp only [RCLike.inner_apply, Complex.conj_conj]; ring
    apply Lp.ext
    filter_upwards [h2, Lp.coeFn_zero ℂ 2 μ] with k h3 h4
    rw [h3, h4]
  have h2 : Dense (LinearMap.range ex' : Set (Lp ℂ 2 μ)) := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top] at h1; exact h1
  have h3 := h2 (h.toLp m)
  rw [mem_closure_iff_seq_limit] at h3
  obtain ⟨u, hu, hl⟩ := h3
  choose c hc using hu
  refine ⟨c, ?_⟩
  have h4 : ∀ n, eLpNorm (fun k => gtr L (c n) k - m k) 2 μ = ‖u n - h.toLp m‖ₑ := by
    intro n
    rw [← hc]
    change _ = ‖(gtr_memLp hL (c n)).toLp (gtr L (c n)) - h.toLp m‖ₑ
    rw [← MemLp.toLp_sub, Lp.enorm_toLp]; rfl
  simp only [h4]
  have := (tendsto_sub_nhds_zero_iff.2 hl).enorm
  rwa [enorm_zero] at this

/-- comparison of finite measures by exponential sums -/
theorem le_of_gtr (hL : NForm L) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ c : E →₀ ℂ, eLpNorm (gtr L c) 2 ν ≤ C * eLpNorm (gtr L c) 2 μ) (A : Set E) (hA : MeasurableSet A) : ν A ≤ C ^ 2 * μ A := by
  have hm : MemLp (A.indicator fun _ => (1 : ℂ)) 2 (μ + ν) := (memLp_const 1).indicator hA.nullMeasurableSet
  obtain ⟨c, hc⟩ := gtr_dense hL hm
  set f : E → ℂ := A.indicator fun _ => (1 : ℂ) with hf
  have hfm : Measurable f := measurable_const.indicator hA
  have b1 : ∀ n, eLpNorm f 2 ν ≤ C * (eLpNorm f 2 μ + eLpNorm (fun k => gtr L (c n) k - f k) 2 (μ + ν)) + eLpNorm (fun k => gtr L (c n) k - f k) 2 (μ + ν) := by
    intro n
    have gm := (gtr_cont hL (c n)).measurable
    have e1 : eLpNorm f 2 ν ≤ eLpNorm (gtr L (c n)) 2 ν + eLpNorm (fun k => gtr L (c n) k - f k) 2 ν := by
      have := eLpNorm_sub_le (μ := ν) (p := 2) (f := gtr L (c n)) (g := fun k => gtr L (c n) k - f k) (by norm_num)
      refine le_trans (le_of_eq ?_) this
      congr 1; funext k; simp
    have e2 : eLpNorm (gtr L (c n)) 2 μ ≤ eLpNorm f 2 μ + eLpNorm (fun k => gtr L (c n) k - f k) 2 μ := by
      have := eLpNorm_add_le (μ := μ) (p := 2) (f := f) (g := fun k => gtr L (c n) k - f k) (by norm_num)
      refine le_trans (le_of_eq ?_) this
      congr 1; funext k; simp
    refine e1.trans (add_le_add ((h (c n)).trans (mul_le_mul_right (e2.trans (add_le_add_right (eLpNorm_mono_measure _ (Measure.le_add_right le_rfl)) _)) C)) (eLpNorm_mono_measure _ (Measure.le_add_left le_rfl)))
  have h3 : eLpNorm f 2 ν ≤ C * eLpNorm f 2 μ := by
    have t1 := (ENNReal.Tendsto.const_mul ((tendsto_const_nhds (x := eLpNorm f 2 μ)).add hc) (Or.inr hC)).add hc
    rw [add_zero, add_zero] at t1
    exact ge_of_tendsto' t1 b1
  rw [eLpNorm_indicator_const hA.nullMeasurableSet (by norm_num) (by norm_num), eLpNorm_indicator_const hA.nullMeasurableSet (by norm_num) (by norm_num)] at h3
  have h4 := pow_le_pow_left₀ zero_le h3 2
  have e : ∀ x : ℝ≥0∞, (x ^ (1 / (2 : ℝ≥0∞).toReal)) ^ 2 = x := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
  rwa [enorm_one, one_mul, one_mul, mul_pow, e, e] at h4
end Dodecagonal
