import Dodecagonal.SpectralOp

/-! # Gaussian averages, the mean ergodic theorem and atoms of the spectral measure -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex Real ProbabilityTheory
open scoped ENNReal InnerProductSpace

/-- The centered Gaussian measure on the plane with standard deviation `r`. -/
noncomputable def gam (r : ℝ) : Measure ℂ := (stdGaussian ℂ).map fun y => r • y

instance (r : ℝ) : IsProbabilityMeasure (gam r) := by
  unfold gam; infer_instance

lemma charFun_gam (r : ℝ) (k : ℂ) : charFun (gam r) k = (Real.exp (-(r ^ 2 * ‖k‖ ^ 2 / 2)) : ℝ) := by
  rw [gam, charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs, ← ofReal_pow, mul_pow, sq_abs]
  push_cast; congr 1; ring

lemma ft_gam (r : ℝ) (k : ℂ) : Rep.ft (gam r) (fun _ => 1) k = (Real.exp (-(r ^ 2 * ‖k‖ ^ 2 / 2)) : ℝ) := by
  rw [← charFun_gam, charFun_apply, Rep.ft]
  simp only [one_mul]
  congr 1; funext y; rw [real_inner_comm]

/-- The character `y ↦ e^{-i ξ·y}`. -/
noncomputable def chr (ξ : ℂ) (y : ℂ) : ℂ := cexp (-(⟪ξ, y⟫_ℝ : ℂ) * I)

lemma chr_norm (ξ y : ℂ) : ‖chr ξ y‖ = 1 := by
  rw [chr, ← ofReal_neg, Complex.norm_exp_ofReal_mul_I]

lemma chr_continuous (ξ : ℂ) : Continuous (chr ξ) := by unfold chr; fun_prop

lemma chr_integrable (ν : Measure ℂ) [IsFiniteMeasure ν] (ξ : ℂ) : Integrable (chr ξ) ν :=
  Integrable.of_bound (C := 1) (chr_continuous ξ).aestronglyMeasurable
    (Eventually.of_forall fun y => (chr_norm ξ y).le)

lemma chr_add (ξ x y : ℂ) : chr ξ (x + y) = chr ξ x * chr ξ y := by
  rw [chr, chr, chr, ← Complex.exp_add, inner_add_right]; congr 1; push_cast; ring

lemma chr_zero_left (y : ℂ) : chr 0 y = 1 := by simp [chr]

lemma chr_zero_right (ξ : ℂ) : chr ξ 0 = 1 := by simp [chr]

lemma chr_neg_left (ξ y : ℂ) : chr (-ξ) y = (starRingEnd ℂ) (chr ξ y) := by
  simp only [chr, inner_neg_left, ← Complex.exp_conj, map_mul, map_neg, conj_ofReal, conj_I]
  congr 1; push_cast; ring

lemma chr_neg_right (ξ y : ℂ) : chr ξ (-y) = (starRingEnd ℂ) (chr ξ y) := by
  rw [← chr_neg_left, chr, chr, inner_neg_right, inner_neg_left]

lemma chr_add_left (ξ η y : ℂ) : chr (ξ + η) y = chr ξ y * chr η y := by
  rw [chr, chr, chr, ← Complex.exp_add, inner_add_left]; congr 1; push_cast; ring

lemma chr_mul_conj (ξ y : ℂ) : chr ξ y * (starRingEnd ℂ) (chr ξ y) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, chr_norm]; simp

lemma ft_chr (ν : Measure ℂ) (ξ k : ℂ) : Rep.ft ν (chr ξ) k = Rep.ft ν (fun _ => 1) (k - ξ) := by
  simp only [Rep.ft, one_mul]
  congr 1; funext y
  rw [chr, ← Complex.exp_add, inner_sub_left]; congr 1; push_cast; ring

lemma ft_gam_chr (r : ℝ) (ξ k : ℂ) :
    Rep.ft (gam r) (chr ξ) k = (Real.exp (-(r ^ 2 * ‖k - ξ‖ ^ 2 / 2)) : ℝ) := by
  rw [ft_chr, ft_gam]

namespace Rep

section banach
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : Rep X)

/-- The eigenspace with frequency `ξ`: `U_x g = e^{i ξ·x} g`. -/
def eig (ξ : ℂ) : Submodule ℂ X where
  carrier := {g | ∀ x, R.U x g = (starRingEnd ℂ) (chr ξ x) • g}
  add_mem' {a b} ha hb x := by rw [map_add, ha, hb, smul_add]
  zero_mem' x := by simp
  smul_mem' c a ha x := by rw [map_smul, ha, smul_comm]

lemma mem_eig {ξ : ℂ} {g : X} : g ∈ R.eig ξ ↔ ∀ x, R.U x g = (starRingEnd ℂ) (chr ξ x) • g := Iff.rfl

lemma eig_isClosed (ξ : ℂ) : IsClosed (R.eig ξ : Set X) := by
  have : (R.eig ξ : Set X) = ⋂ x, {g | R.U x g = (starRingEnd ℂ) (chr ξ x) • g} := by
    ext g; simp [Set.mem_iInter, mem_eig]
  rw [this]
  exact isClosed_iInter fun x => isClosed_eq (R.U x).continuous (continuous_const_smul _)

variable [CompleteSpace X]

lemma U_op (ν : Measure ℂ) [IsFiniteMeasure ν] (ξ x : ℂ) (f : X) :
    R.U x (R.op ν (chr ξ) f) = R.op ν (chr ξ) (R.U x f) := by
  have h := ((R.U x).toContinuousLinearMap).integral_comp_comm (R.op_integrable (chr_integrable ν ξ) f)
  simp only [LinearIsometry.coe_toContinuousLinearMap] at h
  rw [op, ← h, op]
  congr 1; funext y
  rw [map_smul, ← R.add', ← R.add', add_comm]

/-- averages act trivially on the eigenspace -/
lemma op_eig (ν : Measure ℂ) [IsProbabilityMeasure ν] {ξ : ℂ} {g : X} (hg : g ∈ R.eig ξ) :
    R.op ν (chr ξ) g = g := by
  have : ∀ y, chr ξ y • R.U y g = g := fun y => by
    rw [hg, smul_smul, chr_mul_conj, one_smul]
  simp [op, this]

end banach

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)

instance (ξ : ℂ) : CompleteSpace (R.eig ξ) := (R.eig_isClosed ξ).completeSpace_coe

/-- The component `𝖤({ξ}) f` of `f` of frequency `ξ`. -/
noncomputable def atom (ξ : ℂ) (f : X) : X := (R.eig ξ).starProjection f

lemma atom_mem (ξ : ℂ) (f : X) : R.atom ξ f ∈ R.eig ξ := by
  rw [atom, Submodule.starProjection_apply]; exact Submodule.coe_mem _

lemma atom_add (ξ : ℂ) (f g : X) : R.atom ξ (f + g) = R.atom ξ f + R.atom ξ g := map_add _ _ _
lemma atom_sub (ξ : ℂ) (f g : X) : R.atom ξ (f - g) = R.atom ξ f - R.atom ξ g := map_sub _ _ _
lemma atom_smul (ξ c : ℂ) (f : X) : R.atom ξ (c • f) = c • R.atom ξ f := map_smul _ _ _

lemma atom_eq_self {ξ : ℂ} {g : X} (hg : g ∈ R.eig ξ) : R.atom ξ g = g :=
  Submodule.starProjection_eq_self_iff.2 hg

lemma atom_eq_of {ξ : ℂ} {f g : X} (hg : g ∈ R.eig ξ) (h : ∀ e ∈ R.eig ξ, ⟪e, f⟫_ℂ = ⟪e, g⟫_ℂ) :
    R.atom ξ f = g := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hg
  intro e he
  rw [← inner_conj_symm, inner_sub_right, h e he, sub_self, map_zero]

lemma inner_eig {ξ : ℂ} {e : X} (he : e ∈ R.eig ξ) (f : X) (y : ℂ) :
    ⟪e, R.U y f⟫_ℂ = (starRingEnd ℂ) (chr ξ y) * ⟪e, f⟫_ℂ := by
  have : R.U y e = (starRingEnd ℂ) (chr ξ y) • e := he y
  have h2 : e = chr ξ y • R.U y e := by rw [this, smul_smul, chr_mul_conj, one_smul]
  conv_lhs => rw [h2, inner_smul_left, LinearIsometry.inner_map_map]

lemma inner_op_eig (ν : Measure ℂ) [IsProbabilityMeasure ν] {ξ : ℂ} {e : X} (he : e ∈ R.eig ξ) (f : X) :
    ⟪e, R.op ν (chr ξ) f⟫_ℂ = ⟪e, f⟫_ℂ := by
  rw [op, ← integral_inner (R.op_integrable (chr_integrable ν ξ) f)]
  have : ∀ y, ⟪e, chr ξ y • R.U y f⟫_ℂ = ⟪e, f⟫_ℂ := fun y => by
    rw [inner_smul_right, R.inner_eig he, ← mul_assoc, chr_mul_conj, one_mul]
  simp [this]

/-- eigenvectors with different frequencies are orthogonal -/
lemma eig_orthogonal {ξ η : ℂ} (h : ξ ≠ η) {e g : X} (he : e ∈ R.eig ξ) (hg : g ∈ R.eig η) :
    ⟪e, g⟫_ℂ = 0 := by
  by_contra h0
  have key : ∀ y, chr ξ y = chr η y := by
    intro y
    have h1 := R.inner_eig he g y
    rw [hg y, inner_smul_right] at h1
    have h2 := mul_right_cancel₀ h0 h1
    exact (starRingEnd ℂ).injective h2.symm
  -- use Gaussian averages to separate the characters
  have h1 : Rep.ft (gam 1) (chr ξ) ξ = Rep.ft (gam 1) (chr η) ξ := by rw [funext key]
  rw [ft_gam_chr, ft_gam_chr, sub_self] at h1
  have h2 := Real.exp_injective (ofReal_injective h1)
  have h3 : ‖ξ - η‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  apply h3
  have : ‖ξ - η‖ ^ 2 = 0 := by simpa using h2.symm
  simpa using this

lemma tendsto_exp_neg (c : ℝ) :
    Tendsto (fun n : ℝ => Real.exp (-(n ^ 2 * c ^ 2 / 2))) atTop (𝓝 (if c = 0 then 1 else 0)) := by
  by_cases h : c = 0
  · simp [h]
  · rw [if_neg h]
    have h1 : Tendsto (fun n : ℝ => n ^ 2 * c ^ 2 / 2) atTop atTop := by
      have := (tendsto_pow_atTop (α := ℝ) (two_ne_zero)).atTop_mul_const
        (show 0 < c ^ 2 / 2 by positivity)
      refine this.congr fun n => ?_
      ring
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1

/-- the Gaussian profile on the spectral side -/
noncomputable def prof (ξ : ℂ) (n : ℝ) (k : ℂ) : ℝ := Real.exp (-(n ^ 2 * ‖k - ξ‖ ^ 2 / 2))
/-- its limit -/
noncomputable def prof₀ (ξ : ℂ) (k : ℂ) : ℝ := if ‖k - ξ‖ = 0 then 1 else 0

lemma prof_continuous (ξ : ℂ) (n : ℝ) : Continuous (prof ξ n) := by unfold prof; fun_prop
lemma prof_pos (ξ : ℂ) (n : ℝ) (k : ℂ) : 0 < prof ξ n k := Real.exp_pos _
lemma prof_le (ξ : ℂ) (n : ℝ) (k : ℂ) : prof ξ n k ≤ 1 := by
  apply Real.exp_le_one_iff.2
  have : 0 ≤ n ^ 2 * ‖k - ξ‖ ^ 2 / 2 := by positivity
  linarith
lemma prof_tendsto (ξ k : ℂ) : Tendsto (fun n => prof ξ n k) atTop (𝓝 (prof₀ ξ k)) :=
  tendsto_exp_neg ‖k - ξ‖
lemma prof₀_nonneg (ξ k : ℂ) : 0 ≤ prof₀ ξ k := by unfold prof₀; split_ifs <;> simp
lemma prof₀_le (ξ k : ℂ) : prof₀ ξ k ≤ 1 := by unfold prof₀; split_ifs <;> simp
lemma prof₀_of_ne {ξ k : ℂ} (h : k ≠ ξ) : prof₀ ξ k = 0 :=
  if_neg (norm_ne_zero_iff.2 (sub_ne_zero.2 h))
lemma prof₀_measurable (ξ : ℂ) : Measurable (prof₀ ξ) := by
  unfold prof₀
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_eq_fun (by fun_prop) measurable_const
lemma ft_gam_prof (ξ : ℂ) (n : ℝ) (k : ℂ) : ft (gam n) (chr ξ) k = prof ξ n k := ft_gam_chr n ξ k

lemma cauchy_atom (ξ : ℂ) (f : X) : CauchySeq fun n : ℝ => R.op (gam n) (chr ξ) f := by
  let d : ℝ → ℝ := fun n => ∫ k, (prof ξ n k - prof₀ ξ k) ^ 2 ∂(R.spec f)
  have hb : ∀ n k, ‖(prof ξ n k - prof₀ ξ k) ^ 2‖ ≤ 4 := fun n k => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [prof_pos ξ n k, prof_le ξ n k, prof₀_nonneg ξ k, prof₀_le ξ k]
  have hint : ∀ n, Integrable (fun k => (prof ξ n k - prof₀ ξ k) ^ 2) (R.spec f) := fun n =>
    Integrable.of_bound (C := 4)
      (((prof_continuous ξ n).measurable.sub (prof₀_measurable ξ)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun k => hb n k)
  have hd : Tendsto d atTop (𝓝 0) := by
    have : Tendsto d atTop (𝓝 (∫ _, (0:ℝ) ∂(R.spec f))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 4) (Eventually.of_forall fun n => (hint n).1)
        (Eventually.of_forall fun n => Eventually.of_forall fun k => hb n k) (integrable_const _)
        (Eventually.of_forall fun k => ?_)
      have := ((prof_tendsto ξ k).sub_const (prof₀ ξ k)).pow 2
      simpa using this
    simpa using this
  have hdiff : ∀ m n : ℝ, ‖R.op (gam m) (chr ξ) f - R.op (gam n) (chr ξ) f‖ ^ 2 ≤ 2 * d m + 2 * d n := by
    intro m n
    rw [R.norm_op_sub_sq (chr_integrable _ ξ) (chr_integrable _ ξ), ← integral_const_mul,
      ← integral_const_mul, ← integral_add ((hint m).const_mul 2) ((hint n).const_mul 2)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun k => by positivity)
      (((hint m).const_mul 2).add ((hint n).const_mul 2)) (Eventually.of_forall fun k => ?_)
    show ‖ft (gam m) (chr ξ) k - ft (gam n) (chr ξ) k‖ ^ 2
      ≤ 2 * (prof ξ m k - prof₀ ξ k) ^ 2 + 2 * (prof ξ n k - prof₀ ξ k) ^ 2
    rw [ft_gam_prof, ft_gam_prof, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (prof ξ m k - prof₀ ξ k + (prof ξ n k - prof₀ ξ k))]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hd) (ε ^ 2 / 4) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := hN m hm
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1 h2
  have h3 := hdiff m n
  rw [dist_eq_norm]
  have h4 : ‖R.op (gam m) (chr ξ) f - R.op (gam n) (chr ξ) f‖ ^ 2 < ε ^ 2 := by
    linarith [le_abs_self (d m), le_abs_self (d n)]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h4

/-- translating an average -/
lemma U_op_shift (ν : Measure ℂ) [IsFiniteMeasure ν] (ξ x : ℂ) (f : X) :
    R.U x (R.op ν (chr ξ) f) = R.op (ν.map (fun y => x + y)) (fun y => chr ξ (y - x)) f := by
  have hc : Continuous fun y : ℂ => chr ξ (y - x) • R.U y f := by
    have := R.cont' f
    have := chr_continuous ξ
    fun_prop
  rw [R.U_op, op, op, integral_map (by fun_prop) hc.aestronglyMeasurable]
  congr 1; funext y
  rw [← R.add', add_comm y x, add_sub_cancel_left]

lemma ft_shift (ν : Measure ℂ) (ξ x k : ℂ) :
    ft (ν.map (fun y : ℂ => x + y)) (fun y => chr ξ (y - x)) k
      = (starRingEnd ℂ) (chr k x) * ft ν (chr ξ) k := by
  have hc : Continuous fun y : ℂ => chr ξ (y - x) * cexp (⟪k, y⟫_ℝ * I) := by
    have := chr_continuous ξ
    fun_prop
  have e1 : ft (ν.map (fun y : ℂ => x + y)) (fun y => chr ξ (y - x)) k
      = ∫ y, chr ξ (x + y - x) * cexp (⟪k, x + y⟫_ℝ * I) ∂ν :=
    integral_map (by fun_prop) hc.aestronglyMeasurable
  have h0 : (starRingEnd ℂ) (chr k x) = cexp (⟪k, x⟫_ℝ * I) := by
    rw [← chr_neg_left, chr, inner_neg_left]; push_cast; rw [neg_neg]
  have e2 : ∀ y, chr ξ (x + y - x) * cexp (⟪k, x + y⟫_ℝ * I)
      = cexp (⟪k, x⟫_ℝ * I) * (chr ξ y * cexp (⟪k, y⟫_ℝ * I)) := by
    intro y
    rw [add_sub_cancel_left, inner_add_right, ofReal_add, add_mul, Complex.exp_add]; ring
  rw [e1, h0, ft, ← integral_const_mul]
  exact congrArg (fun G : ℂ → ℂ => ∫ y, G y ∂ν) (funext e2)

lemma almost_eig_sq (ξ x : ℂ) (f : X) (n : ℝ) :
    ‖R.U x (R.op (gam n) (chr ξ) f) - (starRingEnd ℂ) (chr ξ x) • R.op (gam n) (chr ξ) f‖ ^ 2
      = ∫ k, ‖(starRingEnd ℂ) (chr k x) - (starRingEnd ℂ) (chr ξ x)‖ ^ 2 * prof ξ n k ^ 2 ∂(R.spec f) := by
  have hi1 : Integrable (fun y => chr ξ (y - x)) ((gam n).map (fun y : ℂ => x + y)) := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun y => (chr_norm ξ _).le)
    have := chr_continuous ξ
    apply Continuous.aestronglyMeasurable; fun_prop
  rw [R.U_op_shift, ← R.op_weight_smul,
    R.norm_op_sub_sq hi1 ((chr_integrable _ ξ).const_mul _)]
  congr 1; funext k
  have b2 : ft (gam n) (fun y => (starRingEnd ℂ) (chr ξ x) * chr ξ y) k
      = (starRingEnd ℂ) (chr ξ x) * ft (gam n) (chr ξ) k := by
    rw [ft, ft, ← integral_const_mul]
    congr 1; funext y; ring
  rw [ft_shift, b2, ← sub_mul, norm_mul, ft_gam_prof, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma almost_eig (ξ x : ℂ) (f : X) :
    Tendsto (fun n : ℝ => R.U x (R.op (gam n) (chr ξ) f)
      - (starRingEnd ℂ) (chr ξ x) • R.op (gam n) (chr ξ) f) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have mk : Measurable fun k : ℂ => (starRingEnd ℂ) (chr k x) := by
    apply Continuous.measurable; unfold chr; fun_prop
  have b : ∀ (n : ℝ) (k : ℂ),
      ‖‖(starRingEnd ℂ) (chr k x) - (starRingEnd ℂ) (chr ξ x)‖ ^ 2 * prof ξ n k ^ 2‖ ≤ 4 := by
    intro n k
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖(starRingEnd ℂ) (chr k x) - (starRingEnd ℂ) (chr ξ x)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [RCLike.norm_conj, RCLike.norm_conj, chr_norm, chr_norm]; norm_num
    have h3 : prof ξ n k ^ 2 ≤ 1 := pow_le_one₀ (prof_pos ξ n k).le (prof_le ξ n k)
    have h4 : ‖(starRingEnd ℂ) (chr k x) - (starRingEnd ℂ) (chr ξ x)‖ ^ 2 ≤ 2 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc _ ≤ (2:ℝ) ^ 2 * 1 := mul_le_mul h4 h3 (sq_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have h0 : Tendsto (fun n : ℝ => ∫ k, ‖(starRingEnd ℂ) (chr k x) - (starRingEnd ℂ) (chr ξ x)‖ ^ 2
      * prof ξ n k ^ 2 ∂(R.spec f)) atTop (𝓝 (∫ _, (0:ℝ) ∂(R.spec f))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 4) (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => Eventually.of_forall fun k => b n k) (integrable_const _)
      (Eventually.of_forall fun k => ?_)
    · exact (((mk.sub_const _).norm.pow_const 2).mul
        ((prof_continuous ξ n).measurable.pow_const 2)).aestronglyMeasurable
    · by_cases hk : k = ξ
      · subst hk; simp
      · have h1 := ((prof_tendsto ξ k).pow 2).const_mul
          (‖(starRingEnd ℂ) (chr k x) - (starRingEnd ℂ) (chr ξ x)‖ ^ 2)
        rw [prof₀_of_ne hk] at h1
        simpa using h1
  rw [integral_zero] at h0
  have h1 := h0.sqrt
  rw [Real.sqrt_zero] at h1
  refine h1.congr fun n => ?_
  rw [← R.almost_eig_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Mean ergodic theorem** (with twist and Gaussian averages). -/
theorem tendsto_atom (ξ : ℂ) (f : X) :
    Tendsto (fun n : ℝ => R.op (gam n) (chr ξ) f) atTop (𝓝 (R.atom ξ f)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (R.cauchy_atom ξ f)
  have hLe : L ∈ R.eig ξ := by
    intro x
    have h1 : Tendsto (fun n : ℝ => R.U x (R.op (gam n) (chr ξ) f)) atTop (𝓝 (R.U x L)) :=
      ((R.U x).continuous.tendsto L).comp hL
    have h2 : Tendsto (fun n : ℝ => (starRingEnd ℂ) (chr ξ x) • R.op (gam n) (chr ξ) f) atTop
        (𝓝 ((starRingEnd ℂ) (chr ξ x) • L)) := hL.const_smul _
    have h4 := tendsto_nhds_unique (R.almost_eig ξ x f) (h1.sub h2)
    exact sub_eq_zero.1 h4.symm
  have hLa : R.atom ξ f = L := by
    refine R.atom_eq_of hLe fun e he => ?_
    have h1 : Tendsto (fun n : ℝ => ⟪e, R.op (gam n) (chr ξ) f⟫_ℂ) atTop (𝓝 ⟪e, L⟫_ℂ) :=
      tendsto_const_nhds.inner hL
    simp only [R.inner_op_eig _ he] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  rwa [hLa]

/-- The mass of the spectral measure at `ξ`. -/
theorem norm_atom_sq (ξ : ℂ) (f : X) : ‖R.atom ξ f‖ ^ 2 = (R.spec f).real {ξ} := by
  have h1 := ((R.tendsto_atom ξ f).norm).pow 2
  have h2 : Tendsto (fun n : ℝ => ‖R.op (gam n) (chr ξ) f‖ ^ 2) atTop (𝓝 ((R.spec f).real {ξ})) := by
    simp only [R.norm_op_sq (chr_integrable _ ξ)]
    have e : (R.spec f).real {ξ} = ∫ k, ({ξ} : Set ℂ).indicator (fun _ => (1:ℝ)) k ∂(R.spec f) := by
      rw [integral_indicator (measurableSet_singleton ξ)]; simp [measureReal_def]
    rw [e]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => Eventually.of_forall fun k => ?_) (integrable_const _)
      (Eventually.of_forall fun k => ?_)
    · exact ((ft_continuous (chr_integrable _ ξ)).norm.pow 2).aestronglyMeasurable
    · rw [ft_gam_chr, Complex.norm_real, norm_pow, norm_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-(n ^ 2 * ‖k - ξ‖ ^ 2 / 2)) ≤ 1 := by
        apply Real.exp_le_one_iff.2
        have : 0 ≤ n ^ 2 * ‖k - ξ‖ ^ 2 / 2 := by positivity
        linarith
      exact pow_le_one₀ (Real.exp_pos _).le this
    · simp only [ft_gam_chr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have := (tendsto_exp_neg ‖k - ξ‖).pow 2
      by_cases hk : k = ξ
      · simp [hk]
      · have h2 : ‖k - ξ‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hk)
        simpa [h2, hk] using this
  exact tendsto_nhds_unique h1 h2

end Rep

/-! ### Transformations of Gaussian measures -/

/-- Rotation invariance. -/
lemma gam_map_mul (κ : ℂ) (r : ℝ) : (gam r).map (fun y => κ * y) = gam (‖κ‖ * r) := by
  apply Measure.ext_of_charFun
  funext k
  rw [charFun_gam, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have : ∀ y : ℂ, ⟪κ * y, k⟫_ℝ = ⟪y, (starRingEnd ℂ) κ * k⟫_ℝ := by
    intro y; simp only [Complex.inner, map_mul]; congr 1; ring
  simp only [this]
  rw [← charFun_apply, charFun_gam, norm_mul, RCLike.norm_conj]
  congr 2; ring

/-- Semigroup property. -/
lemma gam_conv (r s : ℝ) : (gam r) ∗ (gam s) = gam (Real.sqrt (r ^ 2 + s ^ 2)) := by
  apply Measure.ext_of_charFun
  funext k
  rw [charFun_conv, charFun_gam, charFun_gam, charFun_gam, Real.sq_sqrt (by positivity),
    ← ofReal_mul, ← Real.exp_add]
  congr 2; ring

end Dodecagonal
