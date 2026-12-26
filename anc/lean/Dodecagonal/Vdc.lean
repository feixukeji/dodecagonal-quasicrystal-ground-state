import Dodecagonal.Product

/-! # Double averages (van der Corput) and Wiener's lemma -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

section general
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma bdd_integrable {α E : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup E] [SecondCountableTopologyEither α E]
    [TopologicalSpace.PseudoMetrizableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → E}
    (hf : Continuous f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) : Integrable f μ :=
  Integrable.of_bound (C := B) hf.aestronglyMeasurable (Eventually.of_forall hB)

lemma jensen_sq {μ : Measure ℂ} [IsProbabilityMeasure μ] {g : ℂ → H} (hg : Continuous g) {B : ℝ}
    (hB : ∀ z, ‖g z‖ ≤ B) : ‖∫ z, g z ∂μ‖ ^ 2 ≤ ∫ z, ‖g z‖ ^ 2 ∂μ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have i1 : Integrable g μ := bdd_integrable hg hB
  have i2 : Integrable (fun z => ‖g z‖ ^ 2) μ := by
    refine bdd_integrable (B := B ^ 2) (by fun_prop) fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB z) 2
  set m := ∫ z, g z ∂μ
  have h : 0 ≤ ∫ z, ‖g z - m‖ ^ 2 ∂μ := integral_nonneg fun z => by positivity
  have e : ∀ z, ‖g z - m‖ ^ 2 = ‖g z‖ ^ 2 - 2 * (⟪m, g z⟫_ℂ).re + ‖m‖ ^ 2 := by
    intro z
    rw [@norm_sub_sq ℂ, ← inner_conj_symm]
    simp only [RCLike.re_to_complex, Complex.conj_re]
  have i3 : Integrable (fun z => (⟪m, g z⟫_ℂ).re) μ :=
    Complex.reCLM.integrable_comp (i1.const_inner (𝕜 := ℂ) m)
  have h4 : ∫ z, ‖g z - m‖ ^ 2 ∂μ
      = ∫ z, ‖g z‖ ^ 2 ∂μ - 2 * ∫ z, (⟪m, g z⟫_ℂ).re ∂μ + ∫ _, ‖m‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_sub i2 (i3.const_mul 2),
      ← integral_add (by exact i2.sub (i3.const_mul 2)) (integrable_const _)]
    exact congrArg (fun G : ℂ → ℝ => ∫ z, G z ∂μ) (funext e)
  rw [h4] at h
  have e2 : ∫ z, (⟪m, g z⟫_ℂ).re ∂μ = ‖m‖ ^ 2 := by
    have h1 : ∫ z, (⟪m, g z⟫_ℂ).re ∂μ = (∫ z, ⟪m, g z⟫_ℂ ∂μ).re :=
      integral_re (i1.const_inner (𝕜 := ℂ) m)
    rw [h1, integral_inner i1, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [e2] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith

/-- van der Corput's inequality for Gaussian averages -/
lemma vdc_ineq {w : ℂ → H} (hc : Continuous w) {B : ℝ} (hB : ∀ z, ‖w z‖ ≤ B) (M h : ℝ) :
    ‖∫ z, w z ∂(gam (Real.sqrt (M ^ 2 + h ^ 2)))‖ ^ 2
      ≤ (∫ p : ℂ × ℂ, (∫ z, ⟪w (z + p.1), w (z + p.2)⟫_ℂ ∂(gam M)) ∂((gam h).prod (gam h))).re := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let g : ℂ → H := fun z => ∫ x, w (z + x) ∂(gam h)
  have hgc : Continuous g := by
    refine continuous_of_dominated (bound := fun _ => B) (fun z => ?_)
      (fun z => Eventually.of_forall fun x => hB _) (integrable_const _)
      (Eventually.of_forall fun x => by fun_prop)
    exact (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hgB : ∀ z, ‖g z‖ ≤ B := fun z => by
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => hB (z + x))).trans ?_
    simp
  have e1 : ∫ z, w z ∂(gam (Real.sqrt (M ^ 2 + h ^ 2))) = ∫ z, g z ∂(gam M) := by
    rw [← gam_conv, integral_conv]
    rw [gam_conv]
    exact bdd_integrable hc hB
  rw [e1]
  refine (jensen_sq hgc hgB).trans ?_
  have hF : Continuous fun q : ℂ × (ℂ × ℂ) => ⟪w (q.1 + q.2.1), w (q.1 + q.2.2)⟫_ℂ := by fun_prop
  have hFB : ∀ q : ℂ × (ℂ × ℂ), ‖⟪w (q.1 + q.2.1), w (q.1 + q.2.2)⟫_ℂ‖ ≤ B * B := fun q =>
    (norm_inner_le_norm _ _).trans (mul_le_mul (hB _) (hB _) (norm_nonneg _) hB0)
  have e2 : ∀ z, ((‖g z‖ ^ 2 : ℝ) : ℂ)
      = ∫ p : ℂ × ℂ, ⟪w (z + p.1), w (z + p.2)⟫_ℂ ∂((gam h).prod (gam h)) := by
    intro z
    have i1 : Integrable (fun x => w (z + x)) (gam h) :=
      bdd_integrable (hc.comp (continuous_const.add continuous_id)) fun x => hB _
    have hF2 : Integrable (fun p : ℂ × ℂ => ⟪w (z + p.1), w (z + p.2)⟫_ℂ) ((gam h).prod (gam h)) :=
      bdd_integrable (by fun_prop) fun p => hFB (z, p)
    rw [integral_prod _ hF2]
    have : ⟪g z, g z⟫_ℂ = ((‖g z‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← this]
    have h1 : ∀ x, ∫ y, ⟪w (z + x), w (z + y)⟫_ℂ ∂(gam h) = ⟪w (z + x), g z⟫_ℂ := fun x =>
      integral_inner i1 _
    simp only [h1]
    have h2 : ∫ x, ⟪g z, w (z + x)⟫_ℂ ∂(gam h) = ⟪g z, g z⟫_ℂ := integral_inner i1 _
    have h3 := congrArg (starRingEnd ℂ) h2
    rw [← integral_conj] at h3
    simp only [inner_conj_symm] at h3
    exact h3.symm
  have hF3 : Integrable (Function.uncurry fun (z : ℂ) (p : ℂ × ℂ) => ⟪w (z + p.1), w (z + p.2)⟫_ℂ)
      ((gam M).prod ((gam h).prod (gam h))) := bdd_integrable hF hFB
  have e3 : ((∫ z, ‖g z‖ ^ 2 ∂(gam M) : ℝ) : ℂ)
      = ∫ p : ℂ × ℂ, (∫ z, ⟪w (z + p.1), w (z + p.2)⟫_ℂ ∂(gam M)) ∂((gam h).prod (gam h)) := by
    rw [← integral_integral_swap hF3, ← integral_complex_ofReal]
    simp only [e2]
  rw [← e3, Complex.ofReal_re]

end general

section wiener

lemma gam_diff (h : ℝ) : ((gam h).prod (gam h)).map (fun p : ℂ × ℂ => p.2 - p.1)
    = gam (Real.sqrt (h ^ 2 + h ^ 2)) := by
  apply Measure.ext_of_charFun
  funext k
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have e : ∀ p : ℂ × ℂ, cexp (⟪p.2 - p.1, k⟫_ℝ * I) = cexp (⟪p.1, -k⟫_ℝ * I) * cexp (⟪p.2, k⟫_ℝ * I) := by
    intro p
    rw [← Complex.exp_add, inner_sub_left, inner_neg_right]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_prod_mul (fun x : ℂ => cexp (⟪x, -k⟫_ℝ * I)) (fun x : ℂ => cexp (⟪x, k⟫_ℝ * I)),
    ← charFun_apply, ← charFun_apply, charFun_gam, charFun_gam, charFun_gam,
    Real.sq_sqrt (by positivity), ← ofReal_mul, ← Real.exp_add, norm_neg]
  congr 2; ring

/-- the exponential kernel -/
noncomputable def ker (κ : ℂ) (t : ℂ) (q : ℂ × ℂ) : ℂ := cexp (⟪(starRingEnd ℂ) κ * q.1 + q.2, t⟫_ℝ * I)

lemma ker_continuous (κ : ℂ) : Continuous (Function.uncurry (ker κ)) := by
  show Continuous fun r : ℂ × (ℂ × ℂ) => cexp (⟪(starRingEnd ℂ) κ * r.2.1 + r.2.2, r.1⟫_ℝ * I)
  fun_prop

lemma ker_norm (κ : ℂ) (r : ℂ × (ℂ × ℂ)) : ‖Function.uncurry (ker κ) r‖ ≤ 1 :=
  (Complex.norm_exp_ofReal_mul_I _).le

lemma ker_left {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (κ t : ℂ) :
    charFun μ (κ * t) * charFun ν t = ∫ q : ℂ × ℂ, ker κ t q ∂(μ.prod ν) := by
  rw [charFun_apply, charFun_apply, ← integral_prod_mul]
  congr 1; funext q
  rw [← Complex.exp_add, ker]
  have : ⟪(starRingEnd ℂ) κ * q.1 + q.2, t⟫_ℝ = ⟪q.1, κ * t⟫_ℝ + ⟪q.2, t⟫_ℝ := by
    rw [inner_add_left]; congr 1
    simp only [Complex.inner, map_mul, Complex.conj_conj]; congr 1; ring
  rw [this]; congr 1; push_cast; ring

lemma ker_right (κ : ℂ) (s : ℝ) (q : ℂ × ℂ) : ∫ t, ker κ t q ∂(gam s)
    = ((Real.exp (-(s ^ 2 * ‖(starRingEnd ℂ) κ * q.1 + q.2‖ ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [← charFun_gam s, charFun_apply]
  congr 1; funext t; rw [ker, real_inner_comm]

lemma wiener_id {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (κ : ℂ) (s : ℝ) :
    ∫ t, charFun μ (κ * t) * charFun ν t ∂(gam s)
      = ((∫ q : ℂ × ℂ, Real.exp (-(s ^ 2 * ‖(starRingEnd ℂ) κ * q.1 + q.2‖ ^ 2 / 2)) ∂(μ.prod ν) : ℝ) : ℂ) := by
  have hint : Integrable (Function.uncurry (ker κ)) ((gam s).prod (μ.prod ν)) :=
    bdd_integrable (ker_continuous κ) (ker_norm κ)
  simp only [ker_left]
  rw [integral_integral_swap hint]
  simp only [ker_right]
  exact integral_complex_ofReal

/-- Wiener's lemma for a pair of measures -/
lemma wiener {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {κ : ℂ} (hκ : κ ≠ 0) {δ : ℝ}
    (hδ : ∀ k, μ.real {k} ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, (∫ t, charFun μ (κ * t) * charFun ν t ∂(gam s)).re ≤ δ * ν.real Set.univ + ε := by
  let Z : Set (ℂ × ℂ) := {q | (starRingEnd ℂ) κ * q.1 + q.2 = 0}
  have hZ : MeasurableSet Z := measurableSet_eq_fun (by fun_prop) measurable_const
  have lim : Tendsto (fun s : ℝ => ∫ q : ℂ × ℂ,
      Real.exp (-(s ^ 2 * ‖(starRingEnd ℂ) κ * q.1 + q.2‖ ^ 2 / 2)) ∂(μ.prod ν)) atTop
      (𝓝 (∫ q, Z.indicator (fun _ => (1:ℝ)) q ∂(μ.prod ν))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun s => ?_)
      (Eventually.of_forall fun s => Eventually.of_forall fun q => ?_) (integrable_const _)
      (Eventually.of_forall fun q => ?_)
    · apply Continuous.aestronglyMeasurable; fun_prop
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.2
      have : 0 ≤ s ^ 2 * ‖(starRingEnd ℂ) κ * q.1 + q.2‖ ^ 2 / 2 := by positivity
      linarith
    · have h := Rep.tendsto_exp_neg ‖(starRingEnd ℂ) κ * q.1 + q.2‖
      by_cases hq : (starRingEnd ℂ) κ * q.1 + q.2 = 0
      · have hq' : q ∈ Z := hq
        rw [Set.indicator_of_mem hq']; simpa [hq] using h
      · have hq' : q ∉ Z := hq
        rw [Set.indicator_of_notMem hq']; simpa [hq] using h
  have bound : ∫ q, Z.indicator (fun _ => (1:ℝ)) q ∂(μ.prod ν) ≤ δ * ν.real Set.univ := by
    have hδ0 : 0 ≤ δ := measureReal_nonneg.trans (hδ 0)
    have h1 : Integrable (Z.indicator fun _ => (1:ℝ)) (μ.prod ν) :=
      (integrable_const _).indicator hZ
    rw [integral_prod_symm _ h1]
    have h2 : ∀ l, ∫ k, Z.indicator (fun _ => (1:ℝ)) (k, l) ∂μ ≤ δ := by
      intro l
      have h3 : (fun k => Z.indicator (fun _ => (1:ℝ)) (k, l))
          = ({-(l / (starRingEnd ℂ) κ)} : Set ℂ).indicator fun _ => 1 := by
        have hκ' : (starRingEnd ℂ) κ ≠ 0 := (map_ne_zero _).2 hκ
        funext k
        have : (k, l) ∈ Z ↔ k ∈ ({-(l / (starRingEnd ℂ) κ)} : Set ℂ) := by
          simp only [Z, Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · intro h; field_simp; linear_combination h
          · intro h; rw [h]; field_simp; ring
        by_cases hk : (k, l) ∈ Z
        · rw [Set.indicator_of_mem hk, Set.indicator_of_mem (this.1 hk)]
        · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem (fun h => hk (this.2 h))]
      rw [h3, integral_indicator (measurableSet_singleton _)]
      simpa [measureReal_def] using hδ (-(l / (starRingEnd ℂ) κ))
    calc _ ≤ ∫ _, δ ∂ν := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun l => ?_) (integrable_const _)
            (Eventually.of_forall h2)
          exact integral_nonneg fun k => Set.indicator_nonneg (fun _ _ => zero_le_one) _
      _ = _ := by simp [mul_comm]
  have := lim.eventually (gt_mem_nhds (show ∫ q, Z.indicator (fun _ => (1:ℝ)) q ∂(μ.prod ν)
    < δ * ν.real Set.univ + ε by linarith))
  filter_upwards [this] with s hs
  rw [wiener_id, Complex.ofReal_re]; exact hs.le

end wiener

end Dodecagonal
