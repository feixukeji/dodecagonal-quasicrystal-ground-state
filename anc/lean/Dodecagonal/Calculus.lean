import Dodecagonal.Atoms

/-! # Functional calculus

The cyclic space of a vector `f` is `L²` of its spectral measure. -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

section density
variable {μ : Measure ℂ} [IsFiniteMeasure μ]

/-- the exponential `k ↦ e^{ik·x}` -/
noncomputable def ex (x k : ℂ) : ℂ := cexp ((⟪k, x⟫_ℝ : ℂ) * I)

lemma ex_norm (x k : ℂ) : ‖ex x k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma ex_continuous (x : ℂ) : Continuous (ex x) := by unfold ex; fun_prop
lemma ex_continuous' (k : ℂ) : Continuous fun x => ex x k := by unfold ex; fun_prop
lemma ex_add (x y k : ℂ) : ex (x + y) k = ex x k * ex y k := by
  rw [ex, ex, ex, ← Complex.exp_add, inner_add_right]; congr 1; push_cast; ring
lemma ex_neg (x k : ℂ) : ex (-x) k = (starRingEnd ℂ) (ex x k) := by
  rw [ex, ex, ← Complex.exp_conj, inner_neg_right, map_mul, conj_ofReal, conj_I]; congr 1; push_cast; ring
lemma ex_zero (k : ℂ) : ex 0 k = 1 := by simp [ex]
lemma ex_eq_chr (x k : ℂ) : ex x k = (starRingEnd ℂ) (chr k x) := by
  rw [← chr_neg_left, ex, chr, inner_neg_left]; congr 1; push_cast; ring

lemma ex_memLp (x : ℂ) : MemLp (ex x) 2 μ :=
  MemLp.of_bound (ex_continuous x).aestronglyMeasurable 1 (Eventually.of_forall fun k => (ex_norm x k).le)

lemma real_zero {u : ℂ → ℝ} (hu : Integrable u μ) (h : ∀ x, ∫ k, ex x k * (u k : ℂ) ∂μ = 0) :
    u =ᵐ[μ] 0 := by
  have hf : ∀ v : ℂ → ℝ, Integrable v μ → IsFiniteMeasure (μ.withDensity fun k => ENNReal.ofReal (v k)) :=
    fun v hv => isFiniteMeasure_withDensity_ofReal hv.2
  have h1 := hf u hu
  have h2 := hf (-u) hu.neg
  have key : ∀ v : ℂ → ℝ, Integrable v μ → ∀ x,
      charFun (μ.withDensity fun k => ENNReal.ofReal (v k)) x = ∫ k, ex x k * ((max (v k) 0 : ℝ) : ℂ) ∂μ := by
    intro v hv x
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀
      (hv.1.aemeasurable.ennreal_ofReal) (Eventually.of_forall fun k => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [ENNReal.toReal_ofReal', Complex.real_smul]
    rw [mul_comm]; rfl
  have hint : ∀ v : ℂ → ℝ, Integrable v μ → ∀ x, Integrable (fun k => ex x k * ((max (v k) 0 : ℝ) : ℂ)) μ := by
    intro v hv x
    have h3 : Integrable (fun k => ((max (v k) 0 : ℝ) : ℂ)) μ := (hv.pos_part).ofReal
    exact h3.bdd_mul (c := 1) (ex_continuous x).aestronglyMeasurable (Eventually.of_forall fun k => (ex_norm x k).le)
  have e : (μ.withDensity fun k => ENNReal.ofReal (u k)) = μ.withDensity fun k => ENNReal.ofReal ((-u) k) := by
    apply Measure.ext_of_charFun
    funext x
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

lemma complex_zero {g : ℂ → ℂ} (hg : Integrable g μ) (h : ∀ x, ∫ k, ex x k * g k ∂μ = 0) : g =ᵐ[μ] 0 := by
  have hg' : Integrable (fun k => (starRingEnd ℂ) (g k)) μ := by
    refine hg.congr' ?_ ?_
    · exact Complex.continuous_conj.comp_aestronglyMeasurable hg.1
    · exact Eventually.of_forall fun k => (RCLike.norm_conj _).symm
  have h' : ∀ x, ∫ k, ex x k * (starRingEnd ℂ) (g k) ∂μ = 0 := by
    intro x
    have := congrArg (starRingEnd ℂ) (h (-x))
    rw [← integral_conj, map_zero] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [ex_neg, map_mul, Complex.conj_conj]
  have hb : ∀ {v : ℂ → ℂ}, Integrable v μ → ∀ x, Integrable (fun k => ex x k * v k) μ := fun hv x =>
    hv.bdd_mul (c := 1) (ex_continuous x).aestronglyMeasurable (Eventually.of_forall fun k => (ex_norm x k).le)
  have r1 : (fun k => (g k).re) =ᵐ[μ] 0 := by
    refine real_zero hg.re fun x => ?_
    have e : ∀ k, ex x k * (((g k).re : ℝ) : ℂ) = (1/2) * (ex x k * g k) + (1/2) * (ex x k * (starRingEnd ℂ) (g k)) := by
      intro k; rw [Complex.re_eq_add_conj]; ring
    simp only [e]
    rw [integral_add ((hb hg x).const_mul _) ((hb hg' x).const_mul _), integral_const_mul,
      integral_const_mul, h, h']; simp
  have r2 : (fun k => (g k).im) =ᵐ[μ] 0 := by
    refine real_zero hg.im fun x => ?_
    have e : ∀ k, ex x k * (((g k).im : ℝ) : ℂ) = (1/(2*I)) * (ex x k * g k) - (1/(2*I)) * (ex x k * (starRingEnd ℂ) (g k)) := by
      intro k; rw [Complex.im_eq_sub_conj]; ring
    simp only [e]
    rw [integral_sub ((hb hg x).const_mul _) ((hb hg' x).const_mul _), integral_const_mul,
      integral_const_mul, h, h']; simp
  filter_upwards [r1, r2] with k h1 h2
  exact Complex.ext h1 h2

variable (μ) in
/-- finite combinations of exponentials in `L²(μ)` -/
noncomputable def expo : (ℂ →₀ ℂ) →ₗ[ℂ] Lp ℂ 2 μ :=
  Finsupp.linearCombination ℂ fun x => (ex_memLp (μ := μ) x).toLp (ex x)

lemma expo_dense : DenseRange (expo μ) := by
  have h1 : (LinearMap.range (expo μ)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    rw [Submodule.mem_orthogonal] at hg
    have h2 : (g : ℂ → ℂ) =ᵐ[μ] 0 := by
      refine complex_zero ((Lp.memLp g).integrable (by norm_num)) fun x => ?_
      have h3 := hg ((ex_memLp (μ := μ) (-x)).toLp (ex (-x))) ⟨Finsupp.single (-x) 1, by simp [expo]⟩
      rw [L2.inner_def] at h3
      rw [← h3]
      refine integral_congr_ae ?_
      filter_upwards [(ex_memLp (μ := μ) (-x)).coeFn_toLp] with k hk
      rw [hk, ex_neg]
      simp only [RCLike.inner_apply, Complex.conj_conj]; ring
    apply Lp.ext
    filter_upwards [h2, Lp.coeFn_zero ℂ 2 μ] with k h3 h4
    rw [h3, h4]
  have h2 : Dense (LinearMap.range (expo μ) : Set (Lp ℂ 2 μ)) := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top] at h1; exact h1
  exact h2

end density

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)

/-- finite combinations of translates -/
noncomputable def orb (f : X) : (ℂ →₀ ℂ) →ₗ[ℂ] X := Finsupp.linearCombination ℂ fun x => R.U x f

lemma ex_inner (f : X) (x y : ℂ) :
    ⟪(ex_memLp (μ := R.spec f) x).toLp (ex x), (ex_memLp (μ := R.spec f) y).toLp (ex y)⟫_ℂ
      = ⟪R.U x f, R.U y f⟫_ℂ := by
  rw [R.inner_U, ← charFun_spec, L2.inner_def, charFun_apply]
  refine integral_congr_ae ?_
  filter_upwards [(ex_memLp (μ := R.spec f) x).coeFn_toLp, (ex_memLp (μ := R.spec f) y).coeFn_toLp] with k h1 h2
  rw [h1, h2, sub_eq_add_neg y x]
  simp only [RCLike.inner_apply]
  rw [← ex_neg, ← ex_add]; rfl

lemma orb_norm (f : X) (c : ℂ →₀ ℂ) : ‖R.orb f c‖ = ‖expo (R.spec f) c‖ := by
  have h : ⟪R.orb f c, R.orb f c⟫_ℂ = ⟪expo (R.spec f) c, expo (R.spec f) c⟫_ℂ := by
    simp only [orb, expo, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, R.ex_inner]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖R.orb f c‖ ^ 2 = ‖expo (R.spec f) c‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- The isometry `L²(μ_f) → X` with `e^{ik·x} ↦ U_x f`. -/
noncomputable def fcalc (f : X) : Lp ℂ 2 (R.spec f) →ₗᵢ[ℂ] X :=
  (R.orb f).extendOfIsometry expo_dense (R.orb_norm f)

lemma fcalc_ex (f : X) (x : ℂ) : R.fcalc f ((ex_memLp x).toLp (ex x)) = R.U x f := by
  have h := (R.orb f).extendOfIsometry_eq expo_dense (R.orb_norm f) (Finsupp.single x 1)
  simpa [expo, orb, fcalc] using h

open Classical in
/-- `m(D) f` for a function `m` which is square integrable for the spectral measure of `f` -/
noncomputable def sp (f : X) (m : ℂ → ℂ) : X := if h : MemLp m 2 (R.spec f) then R.fcalc f (h.toLp m) else 0

variable {f : X} {m m' : ℂ → ℂ}

lemma sp_def (h : MemLp m 2 (R.spec f)) : R.sp f m = R.fcalc f (h.toLp m) := dif_pos h

lemma sp_congr (h : MemLp m 2 (R.spec f)) (e : m =ᵐ[R.spec f] m') : R.sp f m = R.sp f m' := by
  rw [R.sp_def h, R.sp_def (h.ae_eq e)]; congr 1; exact (MemLp.toLp_eq_toLp_iff h _).2 e

lemma sp_ex (x : ℂ) : R.sp f (ex x) = R.U x f := by rw [R.sp_def (ex_memLp x), fcalc_ex]

lemma sp_one : R.sp f (fun _ => 1) = f := by
  have := R.sp_ex (f := f) 0
  rwa [R.zero', funext ex_zero] at this

lemma sp_add (h : MemLp m 2 (R.spec f)) (h' : MemLp m' 2 (R.spec f)) :
    R.sp f (fun k => m k + m' k) = R.sp f m + R.sp f m' := by
  have e := R.sp_def (h.add h')
  rw [MemLp.toLp_add h h', map_add, ← R.sp_def h, ← R.sp_def h'] at e
  exact e

lemma sp_sub (h : MemLp m 2 (R.spec f)) (h' : MemLp m' 2 (R.spec f)) :
    R.sp f (fun k => m k - m' k) = R.sp f m - R.sp f m' := by
  have e := R.sp_def (h.sub h')
  rw [MemLp.toLp_sub h h', map_sub, ← R.sp_def h, ← R.sp_def h'] at e
  exact e

lemma sp_smul (h : MemLp m 2 (R.spec f)) (c : ℂ) : R.sp f (fun k => c * m k) = c • R.sp f m := by
  rw [R.sp_def h, R.sp_def (h.const_mul c), ← map_smul, ← MemLp.toLp_const_smul]; rfl

lemma inner_sp (h : MemLp m 2 (R.spec f)) (h' : MemLp m' 2 (R.spec f)) :
    ⟪R.sp f m, R.sp f m'⟫_ℂ = ∫ k, (starRingEnd ℂ) (m k) * m' k ∂(R.spec f) := by
  rw [R.sp_def h, R.sp_def h', LinearIsometry.inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp, h'.coeFn_toLp] with k h1 h2
  rw [h1, h2]; simp only [RCLike.inner_apply]; ring

lemma norm_sp_sq (h : MemLp m 2 (R.spec f)) : ‖R.sp f m‖ ^ 2 = ∫ k, ‖m k‖ ^ 2 ∂(R.spec f) := by
  have h1 := R.inner_sp h h
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ∀ k, (starRingEnd ℂ) (m k) * m k = ((‖m k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [Complex.conj_mul']; push_cast; rfl
  simp only [h2] at h1
  rw [integral_complex_ofReal] at h1
  apply Complex.ofReal_injective
  rw [← h1]; push_cast; rfl

/-- a vector whose correlations with the cyclic space of `f` are those of `m(D) f` -/
lemma eq_sp {g : X} (h : MemLp m 2 (R.spec f)) (h1 : ∀ x, ⟪R.U x f, g⟫_ℂ = ∫ k, (starRingEnd ℂ) (ex x k) * m k ∂(R.spec f))
    (h2 : ‖g‖ ^ 2 = ∫ k, ‖m k‖ ^ 2 ∂(R.spec f)) : g = R.sp f m := by
  -- `⟪V c, g⟫ = ⟪c, m⟫` for all `c`
  have key : ∀ c : Lp ℂ 2 (R.spec f), ⟪R.fcalc f c, g⟫_ℂ = ⟪c, h.toLp m⟫_ℂ := by
    intro c
    refine expo_dense.induction_on (p := fun c => ⟪R.fcalc f c, g⟫_ℂ = ⟪c, h.toLp m⟫_ℂ) c ?_ ?_
    · exact isClosed_eq ((R.fcalc f).continuous.inner continuous_const) (continuous_id.inner continuous_const)
    · intro c
      have e : ∀ x, ⟪R.fcalc f ((ex_memLp x).toLp (ex x)), g⟫_ℂ = ⟪(ex_memLp (μ := R.spec f) x).toLp (ex x), h.toLp m⟫_ℂ := by
        intro x
        rw [fcalc_ex, h1, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(ex_memLp (μ := R.spec f) x).coeFn_toLp, h.coeFn_toLp] with k h3 h4
        rw [h3, h4]; simp only [RCLike.inner_apply]; ring
      simp only [expo, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, sum_inner,
        inner_smul_left, e]
  have h3 : ‖g - R.sp f m‖ ^ 2 = 0 := by
    have h4 : ⟪R.sp f m, g⟫_ℂ = ((‖R.sp f m‖ ^ 2 : ℝ) : ℂ) := by
      rw [R.sp_def h, key, LinearIsometry.norm_map, inner_self_eq_norm_sq_to_K]; norm_cast
    have h5 : ‖g‖ ^ 2 = ‖R.sp f m‖ ^ 2 := by rw [h2, R.norm_sp_sq h]
    rw [@norm_sub_sq ℂ, ← inner_conj_symm, h4, h5]
    simp only [conj_ofReal, RCLike.re_to_complex, ofReal_re]; ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))

lemma bdd_memLp {b : ℂ → ℂ} (hb : AEStronglyMeasurable b (R.spec f)) {B : ℝ} (hB : ∀ k, ‖b k‖ ≤ B)
    (h : MemLp m 2 (R.spec f)) : MemLp (fun k => b k * m k) 2 (R.spec f) := by
  refine MemLp.of_le_mul (c := B) h (hb.mul h.aestronglyMeasurable) (Eventually.of_forall fun k => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _)

lemma ex_mul_memLp (x : ℂ) (h : MemLp m 2 (R.spec f)) : MemLp (fun k => ex x k * m k) 2 (R.spec f) :=
  R.bdd_memLp (ex_continuous x).aestronglyMeasurable (fun k => (ex_norm x k).le) h

lemma U_sp (h : MemLp m 2 (R.spec f)) (x : ℂ) : R.U x (R.sp f m) = R.sp f (fun k => ex x k * m k) := by
  refine R.eq_sp (R.ex_mul_memLp x h) (fun y => ?_) ?_
  · have e : R.U y f = R.U x (R.U (y - x) f) := by rw [← R.add']; congr 2; ring
    rw [e, LinearIsometry.inner_map_map, ← R.sp_ex (y - x), R.inner_sp (ex_memLp _) h]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [sub_eq_add_neg y x, ex_add, ex_neg, map_mul, Complex.conj_conj]; ring
  · rw [LinearIsometry.norm_map, R.norm_sp_sq h]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [norm_mul, ex_norm, one_mul]

/-- The spectral measure of `m(D) f` is `|m|² μ_f`. -/
lemma spec_sp (h : MemLp m 2 (R.spec f)) :
    R.spec (R.sp f m) = (R.spec f).withDensity fun k => ENNReal.ofReal (‖m k‖ ^ 2) := by
  have hi : Integrable (fun k => ‖m k‖ ^ 2) (R.spec f) := h.integrable_norm_pow (by norm_num)
  have hf : IsFiniteMeasure ((R.spec f).withDensity fun k => ENNReal.ofReal (‖m k‖ ^ 2)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_spec, R.U_sp h, R.inner_sp h (R.ex_mul_memLp x h), charFun_apply,
    integral_withDensity_eq_integral_toReal_smul₀ hi.1.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun k => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  have : ((‖m k‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) (m k) * m k := by rw [Complex.conj_mul']; push_cast; rfl
  rw [this, ex]; ring

lemma ft_memLp {ν : Measure ℂ} [IsFiniteMeasureOnCompacts ν] {w : ℂ → ℂ} (hw : Integrable w ν)
    (h : MemLp m 2 (R.spec f)) : MemLp (fun k => ft ν w k * m k) 2 (R.spec f) :=
  R.bdd_memLp (ft_continuous hw).aestronglyMeasurable ft_norm_le h

/-- averages act as multipliers -/
lemma op_sp {ν : Measure ℂ} [SFinite ν] [IsFiniteMeasureOnCompacts ν] {w : ℂ → ℂ} (hw : Integrable w ν)
    (h : MemLp m 2 (R.spec f)) :
    R.op ν w (R.sp f m) = R.sp f (fun k => ft ν w k * m k) := by
  have hm := R.ft_memLp hw h
  have hi : Integrable m (R.spec f) := h.integrable (by norm_num)
  have hi2 : Integrable (fun k => ‖m k‖ ^ 2) (R.spec f) := h.integrable_norm_pow (by norm_num)
  refine R.eq_sp hm (fun x => ?_) ?_
  · have e : ∀ y, ⟪R.U x f, w y • R.U y (R.sp f m)⟫_ℂ
        = w y * ∫ k, ((starRingEnd ℂ) (ex x k) * m k) * cexp (⟪k, y⟫_ℝ * I) ∂(R.spec f) := by
      intro y
      rw [inner_smul_right, R.U_sp h, ← R.sp_ex x, R.inner_sp (ex_memLp x) (R.ex_mul_memLp y h)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only [ex]; ring
    have hv : Integrable (fun k => (starRingEnd ℂ) (ex x k) * m k) (R.spec f) := by
      simp only [← ex_neg]
      exact hi.bdd_mul (c := 1) (ex_continuous _).aestronglyMeasurable
        (Eventually.of_forall fun k => (ex_norm _ k).le)
    have h1 : ⟪R.U x f, R.op ν w (R.sp f m)⟫_ℂ = ∫ y, ⟪R.U x f, w y • R.U y (R.sp f m)⟫_ℂ ∂ν :=
      (integral_inner (R.op_integrable hw _) _).symm
    rw [h1, funext e, ft_fubini hw hv]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only; ring
  · rw [R.norm_op_sq hw, R.spec_sp h, integral_withDensity_eq_integral_toReal_smul₀
      hi2.1.aemeasurable.ennreal_ofReal (Eventually.of_forall fun k => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, norm_mul]; ring

lemma op_eq_sp {ν : Measure ℂ} [SFinite ν] [IsFiniteMeasureOnCompacts ν] {w : ℂ → ℂ} (hw : Integrable w ν) (f : X) :
    R.op ν w f = R.sp f (ft ν w) := by
  have h := R.op_sp (f := f) hw (m := fun _ => 1) (memLp_const 1)
  rw [R.sp_one] at h
  simpa using h

end Rep
end Dodecagonal
