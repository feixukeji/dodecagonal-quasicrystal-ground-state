import Dodecagonal.Tight

/-! # Limits of laws of stationary fields -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal InnerProductSpace

lemma p4 (v : ℝ) : 0 ≤ v ^ 4 := by positivity
lemma f4c : Continuous fun g : Path => Path.f₀ g ^ 4 := Path.f₀_continuous.pow 4

/-- truncation -/
noncomputable def clip (R v : ℝ) : ℝ := max (-R) (min R v)
lemma clip_continuous (R : ℝ) : Continuous (clip R) := by unfold clip; fun_prop
lemma clip_abs {R : ℝ} (hR : 0 < R) (v : ℝ) : |clip R v| ≤ R := by
  unfold clip; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
lemma clip_sub {R : ℝ} (hR : 0 < R) (v : ℝ) : |v - clip R v| ≤ v ^ 2 / R := by
  rw [le_div_iff₀ hR]
  unfold clip
  rcases le_total v R with h | h
  · rw [min_eq_right h]
    rcases le_total (-R) v with h' | h'
    · rw [max_eq_right h']; simp; positivity
    · rw [max_eq_left h', abs_of_nonpos (by linarith)]; nlinarith
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; nlinarith

section weak
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  {P : ℕ → ProbabilityMeasure X} {P₀ : ProbabilityMeasure X}

lemma lsc_lintegral (h : Tendsto P atTop (𝓝 P₀)) {g : X → ℝ} (hg : Continuous g) (h0 : 0 ≤ g) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂(P₀ : Measure X) ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (g x) ∂(P n : Measure X)) atTop :=
  lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hg h0
    fun _ hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG

lemma trunc_err {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : Continuous g) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hb : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ ≤ ENNReal.ofReal B) : |∫ x, g x ∂μ - ∫ x, clip R (g x) ∂μ| ≤ B / R := by
  have i2 : Integrable (fun x => g x ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hg.pow 2).measurable.aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  have hL : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.measurable.aestronglyMeasurable).2 i2
  have i1 : Integrable g μ := hL.integrable (by norm_num)
  have i3 : Integrable (fun x => clip R (g x)) μ :=
    Integrable.of_bound ((clip_continuous R).comp hg).measurable.aestronglyMeasurable R (Eventually.of_forall fun x => clip_abs hR _)
  have h2 : ∫ x, g x ^ 2 ∂μ ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) i2.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB hb
  rw [← integral_sub i1 i3]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (i1.sub i3).abs (i2.div_const R) fun x => clip_sub hR (g x)).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right h2 hR.le

/-- convergence of expectations of continuous functions with bounded second moments -/
lemma tendsto_of_sq (h : Tendsto P atTop (𝓝 P₀)) {g : X → ℝ} (hg : Continuous g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(P n : Measure X) ≤ ENNReal.ofReal B) :
    Tendsto (fun n => ∫ x, g x ∂(P n : Measure X)) atTop (𝓝 (∫ x, g x ∂(P₀ : Measure X))) := by
  have hb0 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(P₀ : Measure X) ≤ ENNReal.ofReal B := by
    refine (lsc_lintegral h (hg.pow 2) fun _ => sq_nonneg _).trans ?_
    exact liminf_le_of_le (by isBoundedDefault) fun b hb' => by
      obtain ⟨n, hn⟩ := hb'.exists
      exact hn.trans (hb n)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := 3 * (B + 1) / ε with hR
  have hR0 : 0 < R := by positivity
  have hBR : B / R < ε / 3 := by
    rw [hR, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hc := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h)
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun x => clip R (g x)) ((clip_continuous R).comp hg) R fun x => clip_abs hR0 _)
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := trunc_err hg hB hR0 (hb n)
  have h2 := trunc_err hg hB hR0 hb0
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_lt] at h3 ⊢
  rw [abs_le] at h1 h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end weak

section path
variable {P : ℕ → ProbabilityMeasure Path} {P₀ : ProbabilityMeasure Path}

lemma inv_limit (h : Tendsto P atTop (𝓝 P₀)) (hi : ∀ n, VAddInvariantMeasure ℂ Path (P n : Measure Path)) :
    VAddInvariantMeasure ℂ Path (P₀ : Measure Path) := by
  refine ⟨fun c s hs => ?_⟩
  have hc : Continuous fun g : Path => c +ᵥ g := continuous_const_vadd c
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P P₀ h hc
  have h2 : ∀ n, (P n).map (fun g : Path => c +ᵥ g) = P n := by
    intro n
    apply Subtype.ext
    have := hi n
    exact (measurePreserving_vadd c (P n : Measure Path)).map_eq
  simp only [h2] at h1
  have h3 := tendsto_nhds_unique h1 h
  have h4 : (P₀ : Measure Path).map (fun g : Path => c +ᵥ g) = P₀ := congrArg Subtype.val h3
  calc (P₀ : Measure Path) ((fun g : Path => c +ᵥ g) ⁻¹' s) = (P₀ : Measure Path).map (fun g : Path => c +ᵥ g) s :=
        (Measure.map_apply hc.measurable hs).symm
    _ = _ := by rw [h4]

lemma memLp4_of {μ : Measure Path} {B : ℝ} (h : ∫⁻ g, ENNReal.ofReal (Path.f₀ g ^ 4) ∂μ ≤ ENNReal.ofReal B) : MemLp Path.f₀ 4 μ := by
  have hm : AEStronglyMeasurable Path.f₀ μ := Path.f₀_continuous.measurable.aestronglyMeasurable
  have i4 : Integrable (fun g => Path.f₀ g ^ 4) μ :=
    (lintegral_ofReal_ne_top_iff_integrable f4c.measurable.aestronglyMeasurable
      (Eventually.of_forall fun _ => p4 _)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).1 (i4.congr (Eventually.of_forall fun g => ?_))
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, show 4 = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

lemma lint4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 4 μ)
    {B : ℝ} (h : ∫ g, f g ^ 4 ∂μ ≤ B) : ∫⁻ g, ENNReal.ofReal (f g ^ 4) ∂μ ≤ ENNReal.ofReal B := by
  have i4 : Integrable (fun ω => f ω ^ 4) μ := by
    have := hf.integrable_norm_pow (p := 4) (by norm_num)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs]
    rw [show 4 = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal i4 (Eventually.of_forall fun _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- normalized spectral measures -/
noncomputable def nspm (A : ℝ) (μ : Measure Path) : Measure ℂ :=
  ENNReal.ofReal A⁻¹ • (spm μ Path.f₀ + ENNReal.ofReal (A - ∫ g, Path.f₀ g ^ 2 ∂μ) • Measure.dirac 1)

lemma spm_univ {μ : Measure Path} [IsProbabilityMeasure μ] [VAddInvariantMeasure ℂ Path μ] (hf : MemLp Path.f₀ 4 μ) :
    spm μ Path.f₀ Set.univ = ENNReal.ofReal (∫ g, Path.f₀ g ^ 2 ∂μ) := by
  rw [← m2_eq hf, ← (R2 μ).spec_univ, ofReal_measureReal, spm_eq hf]; rfl

lemma nspm_prob {A : ℝ} (hA : 0 < A) {μ : Measure Path} [IsProbabilityMeasure μ] [VAddInvariantMeasure ℂ Path μ]
    (hf : MemLp Path.f₀ 4 μ) (h : ∫ g, Path.f₀ g ^ 2 ∂μ ≤ A) : IsProbabilityMeasure (nspm A μ) := by
  refine ⟨?_⟩
  have h0 : 0 ≤ ∫ g, Path.f₀ g ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [nspm, Measure.smul_apply, Measure.add_apply, Measure.smul_apply, spm_univ hf, measure_univ, smul_eq_mul, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add h0 (by linarith), ← ENNReal.ofReal_mul (by positivity)]
  rw [show A⁻¹ * (∫ g, Path.f₀ g ^ 2 ∂μ + (A - ∫ g, Path.f₀ g ^ 2 ∂μ)) = 1 by rw [add_sub_cancel]; exact inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one]

lemma nspm_charFun {A : ℝ} (hA : 0 < A) {μ : Measure Path} [IsProbabilityMeasure μ] [VAddInvariantMeasure ℂ Path μ]
    (hf : MemLp Path.f₀ 4 μ) (h : ∫ g, Path.f₀ g ^ 2 ∂μ ≤ A) (x : ℂ) :
    charFun (nspm A μ) x = (A⁻¹ : ℝ) * (((∫ g, Path.f₀ g * g x ∂μ : ℝ) : ℂ)
      + ((A - ∫ g, Path.f₀ g ^ 2 ∂μ : ℝ) : ℂ) * cexp ((⟪(1 : ℂ), x⟫_ℝ : ℂ) * I)) := by
  have hi : ∀ (ν : Measure ℂ) [IsFiniteMeasure ν], Integrable (fun k : ℂ => cexp ((⟪k, x⟫_ℝ : ℂ) * I)) ν := fun ν _ =>
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Eventually.of_forall fun k => by rw [Complex.norm_exp_ofReal_mul_I])
  have h1 := (isSpectral_specF hf).corr x
  rw [← spm_eq hf, charFun_apply] at h1
  have h2 : ∫ g, Path.f₀ g * Path.f₀ (x +ᵥ g) ∂μ = ∫ g, Path.f₀ g * g x ∂μ := by simp only [Path.f₀_vadd]
  rw [h2] at h1
  have : IsFiniteMeasure (ENNReal.ofReal (A - ∫ g, Path.f₀ g ^ 2 ∂μ) • Measure.dirac (1 : ℂ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [charFun_apply, nspm, integral_smul_measure, integral_add_measure (hi _) (hi _), h1, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith)]
  simp only [real_smul]

lemma nspm_elast {A : ℝ} (hA : 0 < A) (μ : Measure Path) :
    ∫⁻ k, ENNReal.ofReal (Wsym k) ∂(nspm A μ) = ENNReal.ofReal A⁻¹ * elast μ Path.f₀ := by
  rw [nspm, lintegral_smul_measure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, elast]
  have : Wsym 1 = 0 := by simp [Wsym]
  rw [this]; simp

/-- the potential energy, shifted to be nonnegative -/
noncomputable def potE (μ : Measure Path) (r : ℝ) : ℝ≥0∞ := ∫⁻ g, ENNReal.ofReal (r * Path.f₀ g ^ 2 - Path.f₀ g ^ 3 + Path.f₀ g ^ 4 + 1) ∂μ

lemma pot_nonneg {r : ℝ} (hr : 0 ≤ r) (v : ℝ) : 0 ≤ r * v ^ 2 - v ^ 3 + v ^ 4 + 1 := by
  have := pot_ge r v hr
  nlinarith [sq_nonneg (v ^ 2 - 1)]

lemma potE_eq {μ : Measure Path} [IsProbabilityMeasure μ] [VAddInvariantMeasure ℂ Path μ] (hf : MemLp Path.f₀ 4 μ) {r : ℝ} (hr : 0 ≤ r) :
    potE μ r = ENNReal.ofReal (energyF μ r Path.f₀ + 1) := by
  have h1 : Integrable (fun g => r * Path.f₀ g ^ 2 - Path.f₀ g ^ 3 + Path.f₀ g ^ 4) μ :=
    (((int2 hf).const_mul r).sub (int3 hf)).add (int4 hf)
  have h2 : energyF μ r Path.f₀ + 1 = ∫ g, (r * Path.f₀ g ^ 2 - Path.f₀ g ^ 3 + Path.f₀ g ^ 4 + 1) ∂μ := by
    have := integral_add h1 (integrable_const (1 : ℝ))
    rw [this]; simp [energyF]
  have h3 : Integrable (fun g => r * Path.f₀ g ^ 2 - Path.f₀ g ^ 3 + Path.f₀ g ^ 4 + 1) μ := h1.add (integrable_const _)
  rw [h2, potE, ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun g => pot_nonneg hr _)]

/-- **Lower semicontinuity.** -/
theorem lsc (h : Tendsto P atTop (𝓝 P₀)) (hi : ∀ n, VAddInvariantMeasure ℂ Path (P n : Measure Path)) {B : ℝ} (hB : 1 ≤ B)
    (h4 : ∀ n, ∫⁻ g, ENNReal.ofReal (Path.f₀ g ^ 4) ∂(P n : Measure Path) ≤ ENNReal.ofReal B) :
    VAddInvariantMeasure ℂ Path (P₀ : Measure Path) ∧ MemLp Path.f₀ 4 (P₀ : Measure Path) ∧
    elast (P₀ : Measure Path) Path.f₀ ≤ liminf (fun n => elast (P n : Measure Path) Path.f₀) atTop ∧
    (∀ r, 0 ≤ r → potE P₀ r ≤ liminf (fun n => potE (P n) r) atTop) ∧
    Tendsto (fun n => ∫ g, Path.f₀ g ^ 2 ∂(P n : Measure Path)) atTop (𝓝 (∫ g, Path.f₀ g ^ 2 ∂(P₀ : Measure Path))) := by
  have hB0 : 0 ≤ B := by linarith
  have i0 := inv_limit h hi
  have h40 : ∫⁻ g, ENNReal.ofReal (Path.f₀ g ^ 4) ∂(P₀ : Measure Path) ≤ ENNReal.ofReal B := by
    refine (lsc_lintegral h f4c fun _ => p4 _).trans ?_
    exact liminf_le_of_le (by isBoundedDefault) fun b hb' => by
      obtain ⟨n, hn⟩ := hb'.exists
      exact hn.trans (h4 n)
  have hf0 := memLp4_of h40
  have hf := fun n => memLp4_of (h4 n)
  have m2 : Tendsto (fun n => ∫ g, Path.f₀ g ^ 2 ∂(P n : Measure Path)) atTop (𝓝 (∫ g, Path.f₀ g ^ 2 ∂(P₀ : Measure Path))) := by
    refine tendsto_of_sq h (Path.f₀_continuous.pow 2) hB0 fun n => ?_
    simpa only [← pow_mul] using h4 n
  refine ⟨i0, hf0, ?_, fun r hr => ?_, m2⟩
  · -- the elastic energy
    have le_sq : ∀ {μ : Measure Path} [IsProbabilityMeasure μ] [VAddInvariantMeasure ℂ Path μ],
        ∫⁻ g, ENNReal.ofReal (Path.f₀ g ^ 4) ∂μ ≤ ENNReal.ofReal B → ∫ g, Path.f₀ g ^ 2 ∂μ ≤ B := by
      intro μ _ _ hμ
      have h1 := m2_sq_le (memLp4_of hμ)
      have h2 : ∫ g, Path.f₀ g ^ 4 ∂μ ≤ B := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => p4 _) f4c.measurable.aestronglyMeasurable]
        exact ENNReal.toReal_le_of_le_ofReal hB0 hμ
      by_contra h3
      push Not at h3
      nlinarith
    have hBp : 0 < B := by linarith
    have p0 := nspm_prob hBp hf0 (le_sq h40)
    have pn : ∀ n, IsProbabilityMeasure (nspm B (P n)) := fun n => (have := hi n; nspm_prob hBp (hf n) (le_sq (h4 n)))
    let ν : ℕ → ProbabilityMeasure ℂ := fun n => ⟨nspm B (P n), pn n⟩
    let ν₀ : ProbabilityMeasure ℂ := ⟨nspm B P₀, p0⟩
    have hT : Tendsto ν atTop (𝓝 ν₀) := by
      rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
      intro x
      have e : ∀ n, charFun (ν n : Measure ℂ) x = _ := fun n =>
        (have := hi n; nspm_charFun hBp (hf n) (le_sq (h4 n)) x)
      have e0 : charFun (ν₀ : Measure ℂ) x = _ := nspm_charFun hBp hf0 (le_sq h40) x
      rw [e0]
      simp only [e]
      have hx : Tendsto (fun n => ∫ g, Path.f₀ g * g x ∂(P n : Measure Path)) atTop (𝓝 (∫ g, Path.f₀ g * g x ∂(P₀ : Measure Path))) := by
        refine tendsto_of_sq h (Path.f₀_continuous.mul (Path.continuous_eval x)) hB0 fun n => ?_
        have := hi n
        have h5 : ∫⁻ g, ENNReal.ofReal (g x ^ 4) ∂(P n : Measure Path) = ∫⁻ g, ENNReal.ofReal (Path.f₀ g ^ 4) ∂(P n : Measure Path) := by
          have := (measurePreserving_vadd x (P n : Measure Path)).lintegral_comp
            (f := fun g => ENNReal.ofReal (Path.f₀ g ^ 4)) (Path.f₀_continuous.pow 4).measurable.ennreal_ofReal
          simpa only [Path.f₀_vadd] using this
        calc ∫⁻ g, ENNReal.ofReal ((Path.f₀ g * g x) ^ 2) ∂(P n : Measure Path)
            ≤ ∫⁻ g, (ENNReal.ofReal (1/2) * ENNReal.ofReal (Path.f₀ g ^ 4) + ENNReal.ofReal (1/2) * ENNReal.ofReal (g x ^ 4)) ∂(P n : Measure Path) := by
              refine lintegral_mono fun g => ?_
              rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              nlinarith [sq_nonneg (Path.f₀ g ^ 2 - g x ^ 2)]
          _ = ENNReal.ofReal (1/2) * ∫⁻ g, ENNReal.ofReal (Path.f₀ g ^ 4) ∂(P n : Measure Path)
              + ENNReal.ofReal (1/2) * ∫⁻ g, ENNReal.ofReal (Path.f₀ g ^ 4) ∂(P n : Measure Path) := by
              rw [lintegral_add_left (f4c.measurable.ennreal_ofReal.const_mul _),
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h5]
          _ ≤ ENNReal.ofReal (1/2) * ENNReal.ofReal B + ENNReal.ofReal (1/2) * ENNReal.ofReal B := by
              gcongr <;> exact h4 n
          _ = ENNReal.ofReal B := by
              rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      refine Tendsto.const_mul _ (Tendsto.add ((continuous_ofReal.tendsto _).comp hx) (Tendsto.mul_const _ ?_))
      exact (continuous_ofReal.tendsto _).comp (m2.const_sub B)
    have h6 := lsc_lintegral hT Wsym_continuous Wsym_nonneg
    simp only [ν, ν₀, ProbabilityMeasure.coe_mk, nspm_elast hBp] at h6
    have hc0 : ENNReal.ofReal B⁻¹ ≠ 0 := by simpa using hBp
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top] at h6
    exact (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).1 h6
  · exact lsc_lintegral h (((continuous_const.mul (Path.f₀_continuous.pow 2)).sub (Path.f₀_continuous.pow 3)).add (Path.f₀_continuous.pow 4) |>.add continuous_const)
      fun g => pot_nonneg hr _

end path
end Dodecagonal
