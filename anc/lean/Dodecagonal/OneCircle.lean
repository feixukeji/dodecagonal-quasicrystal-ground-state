import Dodecagonal.Fibre

/-! # The fourth moment of a field on the unit circle

For an ergodic real field with spectral measure `F` on the unit circle,
`𝔼 φ⁴ ≥ 3 (𝔼 φ²)² - 3 ∑ₖ F({k})²`. -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace
open Rep

/-- the diagonal mass `∑ₖ F({k})²` -/
noncomputable def diagm (F : Measure ℂ) : ℝ := (F.prod F).real {q : ℂ × ℂ | (starRingEnd ℂ) (-1 : ℂ) * q.1 + q.2 = 0}

lemma wiener_lim (F : Measure ℂ) [IsFiniteMeasure F] :
    Tendsto (fun s : ℝ => ∫ t, charFun F (-1 * t) * charFun F t ∂(gam s)) atTop (𝓝 ((diagm F : ℝ) : ℂ)) := by
  let Z : Set (ℂ × ℂ) := {q | (starRingEnd ℂ) (-1 : ℂ) * q.1 + q.2 = 0}
  have hZ : MeasurableSet Z := measurableSet_eq_fun (by fun_prop) measurable_const
  simp only [wiener_id]
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  have e : diagm F = ∫ q, Z.indicator (fun _ => (1:ℝ)) q ∂(F.prod F) := by
    rw [integral_indicator hZ]; simp [diagm, measureReal_def, Z]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n => Eventually.of_forall fun k => ?_) (integrable_const _)
    (Eventually.of_forall fun k => ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have : 0 ≤ n ^ 2 * ‖(starRingEnd ℂ) (-1 : ℂ) * k.1 + k.2‖ ^ 2 / 2 := by positivity
    linarith
  · have h := tendsto_exp_neg ‖(starRingEnd ℂ) (-1 : ℂ) * k.1 + k.2‖
    by_cases hk : k ∈ Z
    · rw [Set.indicator_of_mem hk]
      rwa [if_pos (by rw [show (starRingEnd ℂ) (-1 : ℂ) * k.1 + k.2 = 0 from hk, norm_zero])] at h
    · rw [Set.indicator_of_notMem hk]
      rwa [if_neg (fun h0 => hk (norm_eq_zero.1 h0))] at h

/-! ### The multiplier on `|s| ≤ 2` -/

lemma th_zero {s : ℂ} (h : ‖s‖ = 2) : th s = 0 := by rw [th, if_pos h.le, h]; norm_num

lemma cb_two {s : ℂ} (h : ‖s‖ = 2) (y : ℂ) : cb y s = 1 := by
  have hs : s ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  rw [cb, ind0_ne hs, bet, th_zero h]; simp

/-- the real phase vector -/
noncomputable def vv (s : ℂ) : ℂ := ((√(4 - ‖s‖ ^ 2) / ‖s‖ : ℝ) : ℂ) * (-I * s)

lemma vv_norm {s : ℂ} (hs : s ≠ 0) (h : ‖s‖ ≤ 2) : ‖vv s‖ ^ 2 = 4 - ‖s‖ ^ 2 := by
  have h0 : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs
  have h1 := norm_nonneg s
  rw [vv, norm_mul, norm_mul, norm_neg, norm_I, Complex.norm_real, one_mul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by nlinarith)]
  field_simp

lemma bet_eq {s : ℂ} (h : ‖s‖ ≤ 2) (y : ℂ) : bet y s = ((⟪vv s, y⟫_ℝ : ℝ) : ℂ) := by
  rw [bet, th, if_pos h, vv, ← ofReal_mul]
  congr 1
  simp only [Complex.inner, map_mul, conj_ofReal, map_neg, conj_I, neg_neg, Complex.mul_re, Complex.mul_im, I_re, I_im,
    ofReal_re, ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

lemma cb_norm_sq {s : ℂ} (hs : s ≠ 0) (h : ‖s‖ ≤ 2) (y : ℂ) :
    ‖cb y s‖ ^ 2 = 1 / 2 + 1 / 2 * (cexp ((⟪(2:ℝ) • vv s, y⟫_ℝ : ℂ) * I)).re := by
  rw [cb, ind0_ne hs, sub_zero, one_mul, bet_eq h, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.exp_ofReal_mul_I_re, real_inner_smul_left, Real.cos_sq]
  ring

lemma cb_norm_le {s : ℂ} (h : ‖s‖ ≤ 2) (y : ℂ) : ‖cb y s‖ ^ 2 ≤ 1 := by
  by_cases hs : s = 0
  · rw [hs, cb, ind0_zero]; simp
  · rw [cb_norm_sq hs h, Complex.exp_ofReal_mul_I_re]
    have := Real.cos_le_one ⟪(2:ℝ) • vv s, y⟫_ℝ
    linarith

lemma exp_avg (u : ℂ) (M : ℝ) : Integrable (fun y : ℂ => (cexp ((⟪u, y⟫_ℝ : ℂ) * I)).re) (gam M) ∧
    ∫ y, (cexp ((⟪u, y⟫_ℝ : ℂ) * I)).re ∂(gam M) = Real.exp (-(M ^ 2 * ‖u‖ ^ 2 / 2)) := by
  have hc : Continuous fun y : ℂ => cexp ((⟪u, y⟫_ℝ : ℂ) * I) := by fun_prop
  have hi : Integrable (fun y : ℂ => cexp ((⟪u, y⟫_ℝ : ℂ) * I)) (gam M) :=
    Integrable.of_bound (C := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun y => (Complex.norm_exp_ofReal_mul_I _).le)
  refine ⟨hi.re, ?_⟩
  have h2 := ft_gam M u
  rw [Rep.ft] at h2
  simp only [one_mul] at h2
  have h3 : ∫ y, (cexp ((⟪u, y⟫_ℝ : ℂ) * I)).re ∂(gam M) = (∫ y, cexp ((⟪u, y⟫_ℝ : ℂ) * I) ∂(gam M)).re :=
    integral_re hi
  rw [h3, h2, ofReal_re]

lemma cb_avg {s : ℂ} (hs : s ≠ 0) (h : ‖s‖ ≤ 2) (M : ℝ) :
    ∫ y, ‖cb y s‖ ^ 2 ∂(gam M) = 1 / 2 + 1 / 2 * Real.exp (-(M ^ 2 * (4 * (4 - ‖s‖ ^ 2)) / 2)) := by
  simp only [cb_norm_sq hs h]
  obtain ⟨h1, h2⟩ := exp_avg ((2:ℝ) • vv s) M
  rw [integral_add (integrable_const _) (h1.const_mul _), integral_const_mul, h2, norm_smul, mul_pow, vv_norm hs h]
  simp
  norm_num

lemma cb_measurable : Measurable fun p : ℂ × ℂ => cb p.1 p.2 := by
  have h0 : Measurable ind0 := Complex.measurable_ofReal.comp (prof₀_measurable 0)
  have h1 : Measurable th := by
    unfold th
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)
  have h2 : Measurable fun p : ℂ × ℂ => ((⟪p.2, I * p.1⟫_ℝ / ‖p.2‖ : ℝ) : ℂ) := by fun_prop
  have h3 : Measurable fun p : ℂ × ℂ => bet p.1 p.2 := (h1.comp measurable_snd).mul h2
  have h4 : Measurable fun p : ℂ × ℂ => 1 - ind0 p.2 := measurable_const.sub (h0.comp measurable_snd)
  exact h4.mul (Complex.measurable_cos.comp h3)

/-- the limits of the averages of the squared multiplier -/
noncomputable def ell (s : ℂ) : ℝ := if s = 0 then 0 else if ‖s‖ < 2 then 1 / 2 else if ‖s‖ = 2 then 1 else 0

lemma avg_limit (ρ : Measure ℂ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ s ∂ρ, ‖s‖ ≤ 2) :
    Tendsto (fun M : ℝ => ∫ y, ∫ s, ‖cb y s‖ ^ 2 ∂ρ ∂(gam M)) atTop (𝓝 (∫ s, ell s ∂ρ)) := by
  have hm : Measurable fun p : ℂ × ℂ => ‖cb p.1 p.2‖ ^ 2 := (cb_measurable.norm).pow_const 2
  have hi : ∀ M : ℝ, Integrable (Function.uncurry fun y s => ‖cb y s‖ ^ 2) ((gam M).prod ρ) := by
    intro M
    refine Integrable.of_bound (C := 1) hm.aestronglyMeasurable ?_
    have := (Measure.quasiMeasurePreserving_snd (μ := gam M) (ν := ρ)).ae hρ
    filter_upwards [this] with p hp
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (by positivity)]; exact cb_norm_le hp p.1
  have e : ∀ M : ℝ, ∫ y, ∫ s, ‖cb y s‖ ^ 2 ∂ρ ∂(gam M) = ∫ s, ∫ y, ‖cb y s‖ ^ 2 ∂(gam M) ∂ρ := fun M =>
    integral_integral_swap (hi M)
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun M => ?_)
    (Eventually.of_forall fun M => ?_) (integrable_const _) ?_
  · exact (hi M).integral_prod_right.aestronglyMeasurable
  · filter_upwards [hρ] with s hs
    have := norm_integral_le_of_norm_le_const (μ := gam M) (C := 1) (f := fun y => ‖cb y s‖ ^ 2)
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (by positivity)]; exact cb_norm_le hs y)
    simpa using this
  · filter_upwards [hρ] with s hs
    by_cases h0 : s = 0
    · rw [h0, ell, if_pos rfl]
      have : ∀ y, ‖cb y 0‖ ^ 2 = 0 := fun y => by simp [cb, ind0_zero]
      simp only [this, integral_zero]; exact tendsto_const_nhds
    · simp only [cb_avg h0 hs]
      have h1 := (tendsto_exp_neg (√(4 * (4 - ‖s‖ ^ 2)))).const_mul (1 / 2 : ℝ) |>.const_add (1 / 2 : ℝ)
      have h2 : 0 ≤ 4 * (4 - ‖s‖ ^ 2) := by nlinarith [norm_nonneg s]
      rw [Real.sq_sqrt h2] at h1
      rw [ell, if_neg h0]
      by_cases h3 : ‖s‖ < 2
      · rw [if_neg (by
          refine (Real.sqrt_pos.2 ?_).ne'
          nlinarith [norm_nonneg s])] at h1
        rw [if_pos h3]; simpa using h1
      · have h4 : ‖s‖ = 2 := le_antisymm hs (not_lt.1 h3)
        rw [if_pos (by rw [h4]; norm_num)] at h1
        rw [if_neg h3, if_pos h4]
        norm_num at h1 ⊢; exact h1

/-! ### The field -/
section field
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

lemma sub_atom_norm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X) (b : X) :
    ‖b‖ ^ 2 = ‖R.atom 0 b‖ ^ 2 + ‖b - R.atom 0 b‖ ^ 2 := by
  have h : ⟪R.atom 0 b, b - R.atom 0 b⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal b) _ (R.atom_mem 0 b)
  have h2 := norm_add_sq (𝕜 := ℂ) (R.atom 0 b) (b - R.atom 0 b)
  rw [h, add_sub_cancel] at h2
  simpa using h2

lemma cb_int (y : ℂ) (f : (R4 P).He) : Integrable (fun s => ‖cb y s‖ ^ 2) ((R2 P).spec (mul4 P f.1 f.1)) ∧
    ‖prodw (-1) f.1 f.1 y‖ ^ 2 = ‖(R2 P).atom 0 (prodw (-1) f.1 f.1 y)‖ ^ 2 + ∫ s, ‖cb y s‖ ^ 2 ∂((R2 P).spec (mul4 P f.1 f.1)) := by
  have h := rp_W y f
  refine ⟨h.mem.integrable_norm_pow (by norm_num), ?_⟩
  rw [sub_atom_norm (R2 P), h.eq, (R2 P).norm_sp_sq h.mem]

/-- The spectrum of `f²` lies in the disc of radius two. -/
theorem spec_sq (f : (R4 P).He) : ∀ᵐ s ∂((R2 P).spec (mul4 P f.1 f.1)), ‖s‖ ≤ 2 := by
  set ρ := (R2 P).spec (mul4 P f.1 f.1) with hρ
  have key : ∀ y : ℂ, ∀ᵐ s ∂ρ, ¬ (2 < ‖s‖ ∧ ⟪s, I * y⟫_ℝ ≠ 0) := by
    intro y
    let S : Set ℂ := {s | 2 < ‖s‖}
    have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
    let u : ℂ → ℝ := S.indicator fun s => (√(‖s‖ ^ 2 - 4) * (⟪s, I * y⟫_ℝ / ‖s‖)) ^ 2
    have hum : Measurable u := Measurable.indicator (by fun_prop) hS
    have hu0 : ∀ s, 0 ≤ u s := fun s => Set.indicator_nonneg (fun s _ => sq_nonneg _) s
    have h1 : ∀ t : ℝ, ∀ s, t ^ 2 * u s ≤ ‖cb ((t:ℂ) * y) s‖ ^ 2 := by
      intro t s
      by_cases hs : s ∈ S
      · have hs' : 2 < ‖s‖ := hs
        have h0 : s ≠ 0 := fun h0 => by rw [h0, norm_zero] at hs'; linarith
        simp only [u, Set.indicator_of_mem hs]
        rw [cb, ind0_ne h0, sub_zero, one_mul, bet_smul, bet, th, if_neg (not_le.2 hs')]
        set x := √(‖s‖ ^ 2 - 4) * (⟪s, I * y⟫_ℝ / ‖s‖)
        have e : (t : ℂ) * (I * ((√(‖s‖ ^ 2 - 4) : ℝ) : ℂ) * ((⟪s, I * y⟫_ℝ / ‖s‖ : ℝ) : ℂ)) = ((t * x : ℝ) : ℂ) * I := by
          simp only [x]; push_cast; ring
        rw [e, Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_pow]
        have h2 : |t * x| ≤ Real.cosh (t * x) := by
          rw [← Real.cosh_abs]
          have h3 := Real.add_one_le_exp |t * x|
          have h4 := Real.add_one_le_exp (-|t * x|)
          have h5 := Real.cosh_eq |t * x|
          have h6 := Real.quadratic_le_exp_of_nonneg (abs_nonneg (t * x))
          rw [h5]
          nlinarith [sq_nonneg (|t * x| - 1), Real.exp_pos (-|t * x|)]
        rw [← sq_abs (t * x)]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      · simp only [u, Set.indicator_of_notMem hs, mul_zero]; positivity
    have hui : Integrable u ρ := by
      refine ((cb_int y f).1).mono' hum.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (hu0 s)]
      have := h1 1 s; simpa using this
    have h2 : ∀ t : ℝ, t ^ 2 * ∫ s, u s ∂ρ ≤ (‖f.1‖ * ‖f.1‖) ^ 2 := by
      intro t
      rw [← integral_const_mul]
      refine (integral_mono (hui.const_mul _) (cb_int _ f).1 (h1 t)).trans ?_
      have h3 := (cb_int ((t:ℂ) * y) f).2
      have h4 := pow_le_pow_left₀ (norm_nonneg _) (prodw_norm (-1) f.1 f.1 ((t:ℂ) * y)) 2
      nlinarith [sq_nonneg ‖(R2 P).atom 0 (prodw (-1) f.1 f.1 ((t:ℂ) * y))‖]
    have h3 : ∫ s, u s ∂ρ = 0 := by
      by_contra hne
      have hpos : 0 < ∫ s, u s ∂ρ := lt_of_le_of_ne (integral_nonneg hu0) (Ne.symm hne)
      obtain ⟨n, hn⟩ := exists_nat_gt ((‖f.1‖ * ‖f.1‖) ^ 2 / ∫ s, u s ∂ρ)
      rw [div_lt_iff₀ hpos] at hn
      have h4 := h2 (n + 1)
      have h5 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      nlinarith
    have h4 := (integral_eq_zero_iff_of_nonneg hu0 hui).1 h3
    filter_upwards [h4] with s hs ⟨h5, h6⟩
    simp only [u, Set.indicator_of_mem (show s ∈ S from h5), Pi.zero_apply] at hs
    have h7 : 0 < √(‖s‖ ^ 2 - 4) := Real.sqrt_pos.2 (by nlinarith)
    have h8 : ‖s‖ ≠ 0 := by linarith
    exact pow_ne_zero 2 (mul_ne_zero h7.ne' (div_ne_zero h6 h8)) hs
  filter_upwards [key 1, key I] with s h1 h2
  by_contra h
  rw [not_le] at h
  have e1 : ⟪s, I * 1⟫_ℝ = s.im := by simp [Complex.inner]
  have e2 : ⟪s, I * I⟫_ℝ = -s.re := by simp [Complex.inner]
  rw [e1] at h1; rw [e2] at h2
  have h3 : s.im = 0 := by by_contra h3; exact h1 ⟨h, h3⟩
  have h4 : s.re = 0 := by by_contra h4; exact h2 ⟨h, neg_ne_zero.2 h4⟩
  have : s = 0 := Complex.ext h4 h3
  rw [this, norm_zero] at h; linarith

variable [ErgodicVAdd ℂ Ω P]

omit [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] [VAddInvariantMeasure ℂ Ω P] [ErgodicVAdd ℂ Ω P] in
lemma const_norm (c : ℂ) : ‖Lp.const 2 P c‖ = ‖c‖ := by
  have h := Lp.norm_const (μ := P) (p := 2) (c := c) (by norm_num) 
  rw [h, measureReal_def, measure_univ]; simp

lemma atom_prodw {f : Lp ℂ 4 P} (hr : star f = f) (y : ℂ) :
    ((‖(R2 P).atom 0 (prodw (-1) f f y)‖ ^ 2 : ℝ) : ℂ)
      = charFun ((R2 P).spec (incl P f)) (-1 * ((2:ℝ) * y)) * charFun ((R2 P).spec (incl P f)) ((2:ℝ) * y) := by
  have h1 : ∫ ω, prodw (-1) f f y ω ∂P = charFun ((R2 P).spec (incl P f)) ((2:ℝ) * y) := by
    have e : prodw (-1) f f y = mul4 P (star ((R4 P).U (-1 * y) f)) ((R4 P).U y f) := by
      rw [prodw, ← R4_star, hr]
    rw [e, integral_star_mul, corr_incl]; congr 1; push_cast; ring
  have h2 : charFun ((R2 P).spec (incl P f)) (-1 * ((2:ℝ) * y)) = (starRingEnd ℂ) (charFun ((R2 P).spec (incl P f)) ((2:ℝ) * y)) := by
    rw [neg_one_mul, charFun_neg]
  rw [atom_zero, h1, h2, const_norm]
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

lemma charFun_continuous (b : Lp ℂ 4 P) : Continuous (charFun ((R2 P).spec (incl P b))) := by
  have : charFun ((R2 P).spec (incl P b)) = fun x => ⟪incl P b, (R2 P).U x (incl P b)⟫_ℂ := funext ((R2 P).charFun_spec _)
  rw [this]; exact (R2 P).corr_continuous _

lemma integral_gam_two {g : ℂ → ℂ} (hg : Continuous g) (M : ℝ) : ∫ t, g t ∂(gam (2 * M)) = ∫ z, g ((2:ℝ) * z) ∂(gam M) := by
  have h2 : gam (2 * M) = (gam M).map fun y => ((2:ℝ) : ℂ) * y := by
    rw [gam_map_mul]; congr 1; rw [Complex.norm_real]; norm_num
  rw [h2, integral_map (by fun_prop) hg.aestronglyMeasurable]

/-- the average of `‖(U_{-z} f)(U_z f)‖²` in terms of `F` and of the multiplier -/
lemma avg_split (f : (R4 P).He) (hr : star f.1 = f.1) (M : ℝ) :
    ∫ z, ⟪prodw (-1) f.1 f.1 z, prodw (-1) f.1 f.1 z⟫_ℂ ∂(gam M)
      = (∫ t, charFun ((R2 P).spec (incl P f.1)) (-1 * t) * charFun ((R2 P).spec (incl P f.1)) t ∂(gam (2 * M)))
        + ((∫ z, ∫ s, ‖cb z s‖ ^ 2 ∂((R2 P).spec (mul4 P f.1 f.1)) ∂(gam M) : ℝ) : ℂ) := by
  have hcF := charFun_continuous f.1
  set φ := charFun ((R2 P).spec (incl P f.1)) with hφ
  set J : ℂ → ℝ := fun z => ∫ s, ‖cb z s‖ ^ 2 ∂((R2 P).spec (mul4 P f.1 f.1)) with hJ
  have hc1 : Continuous fun z => prodw (-1) f.1 f.1 z := prodw_continuous _ _ _
  have hcG : Continuous fun z : ℂ => φ (-1 * ((2:ℝ) * z)) * φ ((2:ℝ) * z) :=
    (hcF.comp (by fun_prop)).mul (hcF.comp (by fun_prop))
  have e0 : ∀ z, ⟪prodw (-1) f.1 f.1 z, prodw (-1) f.1 f.1 z⟫_ℂ = φ (-1 * ((2:ℝ) * z)) * φ ((2:ℝ) * z) + (J z : ℂ) := by
    intro z
    rw [hφ, ← atom_prodw hr, ← ofReal_add, hJ, ← (cb_int z f).2, inner_self_eq_norm_sq_to_K]; norm_cast
  have bF : ∀ x, ‖φ x‖ ≤ ((R2 P).spec (incl P f.1)).real Set.univ := fun x => norm_charFun_le x
  have i1 : Integrable (fun z : ℂ => φ (-1 * ((2:ℝ) * z)) * φ ((2:ℝ) * z)) (gam M) := by
    refine bdd_integrable (B := ((R2 P).spec (incl P f.1)).real Set.univ * ((R2 P).spec (incl P f.1)).real Set.univ) hcG fun z => ?_
    rw [norm_mul]; exact mul_le_mul (bF _) (bF _) (norm_nonneg _) measureReal_nonneg
  have i0 : Integrable (fun z => ⟪prodw (-1) f.1 f.1 z, prodw (-1) f.1 f.1 z⟫_ℂ) (gam M) := by
    refine bdd_integrable (B := (‖f.1‖ * ‖f.1‖) * (‖f.1‖ * ‖f.1‖)) (hc1.inner hc1) fun z => ?_
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (prodw_norm _ _ _ _) (prodw_norm _ _ _ _) (norm_nonneg _) (by positivity))
  have i2 : Integrable (fun z : ℂ => ((J z : ℝ) : ℂ)) (gam M) := by
    refine (i0.sub i1).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]; rw [e0]; ring
  have hcH : Continuous fun t => φ (-1 * t) * φ t := (hcF.comp (by fun_prop)).mul hcF
  simp only [e0]
  rw [integral_add i1 i2, integral_complex_ofReal, integral_gam_two hcH]

/-- the squared norm of the pair average -/
lemma mass_split (f : (R4 P).He) (hr : star f.1 = f.1) :
    (‖incl P f.1‖ ^ 2) ^ 2 = diagm ((R2 P).spec (incl P f.1)) + ∫ s, ell s ∂((R2 P).spec (mul4 P f.1 f.1)) := by
  set F := (R2 P).spec (incl P f.1) with hF
  set m := ‖incl P f.1‖ ^ 2 with hm
  have a1 : Tendsto (fun M : ℝ => ∫ z, ⟪prodw (-1) f.1 f.1 z, prodw (-1) f.1 f.1 z⟫_ℂ ∂(gam M)) atTop (𝓝 (((m * m : ℝ)) : ℂ)) := by
    have h := corr_limit (κ := -1) (by norm_num) f.1 f.1 0 0
    simp only [add_zero, sub_self, mul_zero, charFun_zero] at h
    have e : F.real Set.univ = m := (R2 P).spec_univ _
    rw [e] at h
    push_cast; exact h
  have a3 : Tendsto (fun M : ℝ => ∫ t, charFun F (-1 * t) * charFun F t ∂(gam (2 * M))) atTop (𝓝 ((diagm F : ℝ) : ℂ)) :=
    (wiener_lim F).comp (tendsto_id.const_mul_atTop two_pos)
  have a4 := (Complex.continuous_ofReal.tendsto _).comp (avg_limit ((R2 P).spec (mul4 P f.1 f.1)) (spec_sq f))
  simp only [avg_split f hr] at a1
  have a5 := tendsto_nhds_unique a1 (a3.add a4)
  rw [sq]; exact_mod_cast a5

/-- the circle of radius two -/
def T2 : Set ℂ := {s | ‖s‖ = 2}
lemma T2_meas : MeasurableSet T2 := measurableSet_eq_fun (by fun_prop) measurable_const
noncomputable def i2 : ℂ → ℂ := T2.indicator fun _ => 1
lemma i2_memLp (ρ : Measure ℂ) [IsFiniteMeasure ρ] : MemLp i2 2 ρ := (memLp_const 1).indicator T2_meas.nullMeasurableSet

lemma b1 (f : (R4 P).He) (z : ℂ) : ⟪(R2 P).sp (mul4 P f.1 f.1) i2, prodw (-1) f.1 f.1 z⟫_ℂ
    = ((((R2 P).spec (mul4 P f.1 f.1)).real T2 : ℝ) : ℂ) := by
  set A := mul4 P f.1 f.1
  have mi2 := i2_memLp ((R2 P).spec A)
  have h := rp_W z f
  have e1 : prodw (-1) f.1 f.1 z = (R2 P).atom 0 (prodw (-1) f.1 f.1 z) + (R2 P).sp A (cb z) := by rw [← h.eq]; abel
  obtain ⟨m0, e0⟩ := atom_zero_sp mi2
  have e2 : ⟪(R2 P).sp A i2, (R2 P).atom 0 (prodw (-1) f.1 f.1 z)⟫_ℂ = 0 := by
    have h1 : (R2 P).atom 0 ((R2 P).sp A i2) = 0 := by
      rw [e0]
      have : (fun k => ind0 k * i2 k) = fun _ => (0:ℂ) * 1 := by
        funext k
        by_cases hk : k = 0
        · have : (0:ℂ) ∉ T2 := by simp [T2]
          rw [hk]; simp [i2, Set.indicator_of_notMem this]
        · rw [ind0_ne hk]; simp
      rw [this, (R2 P).sp_smul (memLp_const 1), zero_smul]
    have h2 := (Submodule.mem_orthogonal' _ _).1 (Submodule.sub_starProjection_mem_orthogonal (K := (R2 P).eig 0) ((R2 P).sp A i2))
      _ ((R2 P).atom_mem 0 (prodw (-1) f.1 f.1 z))
    change ⟪(R2 P).sp A i2 - (R2 P).atom 0 ((R2 P).sp A i2), _⟫_ℂ = 0 at h2
    rwa [h1, sub_zero] at h2
  rw [e1, inner_add_right, e2, zero_add, (R2 P).inner_sp mi2 h.mem]
  have e3 : ∀ s, (starRingEnd ℂ) (i2 s) * cb z s = T2.indicator (fun _ => (1:ℂ)) s := by
    intro s
    by_cases hs : s ∈ T2
    · simp only [i2, Set.indicator_of_mem hs, map_one, one_mul]; exact cb_two hs z
    · simp only [i2, Set.indicator_of_notMem hs, map_zero, zero_mul]
  simp only [e3]
  rw [integral_indicator T2_meas]; simp

/-- the mass of `f²` on the outer circle is at most the diagonal mass -/
lemma outer_le (f : (R4 P).He) :
    ((R2 P).spec (mul4 P f.1 f.1)).real T2 ≤ diagm ((R2 P).spec (incl P f.1)) := by
  set F := (R2 P).spec (incl P f.1) with hF
  set A := mul4 P f.1 f.1 with hA
  set ρ := (R2 P).spec A with hρ
  have mi2 := i2_memLp ρ
  have hc1 : Continuous fun z => prodw (-1) f.1 f.1 z := prodw_continuous _ _ _
  have b2 : ∀ r : ℝ, ρ.real T2 ≤ ‖(R2 P).sp A i2‖ * ‖avgw (-1) f.1 f.1 r‖ := by
    intro r
    have h1 : ⟪(R2 P).sp A i2, avgw (-1) f.1 f.1 r⟫_ℂ = ((ρ.real T2 : ℝ) : ℂ) := by
      rw [avgw, ← integral_inner (bdd_integrable hc1 (prodw_norm _ _ _))]
      simp only [hA, b1]; simp [hρ, hA]
    have h2 := norm_inner_le_norm (𝕜 := ℂ) ((R2 P).sp A i2) (avgw (-1) f.1 f.1 r)
    rw [h1, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg] at h2
    exact h2
  have b3 : ‖(R2 P).sp A i2‖ ^ 2 = ρ.real T2 := by
    rw [(R2 P).norm_sp_sq mi2]
    have : ∀ s, ‖i2 s‖ ^ 2 = T2.indicator (fun _ => (1:ℝ)) s := by
      intro s
      by_cases hs : s ∈ T2
      · simp [i2, Set.indicator_of_mem hs]
      · simp [i2, Set.indicator_of_notMem hs]
    simp only [this]
    rw [integral_indicator T2_meas]; simp [hρ]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr'⟩ := (vdc_bound_gen (κ := -1) (by norm_num) f.1 f.1 (Λ := diagm F) (fun ε hε => by
    have h1 := (Complex.continuous_re.tendsto _).comp (wiener_lim F)
    rw [ofReal_re] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (show diagm F < diagm F + ε by linarith))] with s hs using hs.le) hε).exists
  have h1 := b2 r
  have h0 : 0 ≤ ρ.real T2 := measureReal_nonneg
  have h2 : ρ.real T2 ^ 2 ≤ ρ.real T2 * (diagm F + ε) := by
    calc _ ≤ (‖(R2 P).sp A i2‖ * ‖avgw (-1) f.1 f.1 r‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = ρ.real T2 * ‖avgw (-1) f.1 f.1 r‖ ^ 2 := by rw [mul_pow, b3]
      _ ≤ _ := mul_le_mul_of_nonneg_left hr' h0
  rcases h0.eq_or_lt with h3 | h3
  · rw [← h3]
    have : 0 ≤ diagm F := measureReal_nonneg
    linarith
  · nlinarith

/-- counting the total mass of `f²` -/
lemma ell_mass (ρ : Measure ℂ) [IsFiniteMeasure ρ] (hsup : ∀ᵐ s ∂ρ, ‖s‖ ≤ 2) :
    2 * ∫ s, ell s ∂ρ + ρ.real {0} - ρ.real T2 = ρ.real Set.univ := by
  have c1 : ∀ᵐ s ∂ρ, 2 * ell s + ({0} : Set ℂ).indicator (fun _ => (1:ℝ)) s - T2.indicator (fun _ => (1:ℝ)) s = 1 := by
    filter_upwards [hsup] with s hs
    by_cases h0 : s = 0
    · have h1 : (0:ℂ) ∉ T2 := by simp [T2]
      rw [h0, Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem h1, ell, if_pos rfl]; norm_num
    · rw [Set.indicator_of_notMem (by simpa using h0), ell, if_neg h0]
      by_cases h2 : ‖s‖ < 2
      · have h3 : s ∉ T2 := fun h => by rw [show ‖s‖ = 2 from h] at h2; exact lt_irrefl _ h2
        rw [if_pos h2, Set.indicator_of_notMem h3]; norm_num
      · have h3 : ‖s‖ = 2 := le_antisymm hs (not_lt.1 h2)
        rw [if_neg h2, if_pos h3, Set.indicator_of_mem (show s ∈ T2 from h3)]; norm_num
  have hell : Integrable ell ρ := by
    have h1 : Measurable ell := by
      unfold ell
      exact Measurable.ite (measurableSet_singleton 0) measurable_const (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        measurable_const (Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const measurable_const))
    refine Integrable.of_bound (C := 1) h1.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    unfold ell; split_ifs <;> norm_num
  have i0 : Integrable (({0} : Set ℂ).indicator fun _ => (1:ℝ)) ρ := (integrable_const _).indicator (measurableSet_singleton 0)
  have iT : Integrable (T2.indicator fun _ => (1:ℝ)) ρ := (integrable_const _).indicator T2_meas
  have i3 : Integrable (fun s => 2 * ell s + ({0} : Set ℂ).indicator (fun _ => (1:ℝ)) s) ρ := (hell.const_mul 2).add i0
  have h1 := integral_congr_ae c1
  rw [integral_sub i3 iT, integral_add (hell.const_mul 2) i0, integral_const_mul, integral_indicator T2_meas,
    integral_indicator (measurableSet_singleton 0)] at h1
  simpa [measureReal_def] using h1

/-- **Fourth moments on one circle.** -/
theorem quartic_circle (f : (R4 P).He) (hr : star f.1 = f.1) :
    3 * (‖incl P f.1‖ ^ 2) ^ 2 - 3 * diagm ((R2 P).spec (incl P f.1)) ≤ ‖f.1‖ ^ 4 := by
  have a6 := mass_split f hr
  have b4 := outer_le f
  have c2 := ell_mass ((R2 P).spec (mul4 P f.1 f.1)) (spec_sq f)
  have c0 : ((R2 P).spec (mul4 P f.1 f.1)).real {0} = (‖incl P f.1‖ ^ 2) ^ 2 := by
    have h1 := (R2 P).norm_atom_sq 0 (mul4 P f.1 f.1)
    have e : ∫ ω, mul4 P f.1 f.1 ω ∂P = (((‖incl P f.1‖ ^ 2 : ℝ)) : ℂ) := by
      have h2 := integral_star_mul f.1 f.1
      rw [hr] at h2
      rw [h2, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← h1, atom_zero, e, const_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have c3 : ((R2 P).spec (mul4 P f.1 f.1)).real Set.univ = ‖f.1‖ ^ 4 := by
    rw [(R2 P).spec_univ, norm4_pow]
    have h1 : ((‖mul4 P f.1 f.1‖ ^ 2 : ℝ) : ℂ) = ((∫ ω, ‖f.1 ω‖ ^ 4 ∂P : ℝ) : ℂ) := by
      have : ⟪mul4 P f.1 f.1, mul4 P f.1 f.1⟫_ℂ = ((‖mul4 P f.1 f.1‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← this, inner2, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [mul4_coe f.1 f.1] with ω h
      rw [h, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul]; push_cast; ring
    exact_mod_cast h1
  rw [c3, c0] at c2
  linarith

end field
end Dodecagonal
