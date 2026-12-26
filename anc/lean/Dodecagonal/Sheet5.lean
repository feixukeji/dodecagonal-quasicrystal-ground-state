import Dodecagonal.Sheet4
import Dodecagonal.VdcField

/-! # Averages over translations of the second factor

If the product `(U_y b)(U_z c)`, localized to a set of frequencies, is a sum of two vectors on which translations act
through the wave vectors of the two sheets, then the spectral measures of these vectors, lifted to the sheets, are
bounded by the product of the spectral measures of `b` and `c`. -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ContDiff
open Rep

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}

/-- the density of the complex measure `⟪u, m(D) v⟫` -/
theorem exists_cross (R : Rep X) (u v : X) : ∃ D : ℂ → ℂ, MemLp D 2 (R.spec v) ∧ ∀ m, MemLp m 2 (R.spec v) → ⟪u, R.sp v m⟫_ℂ = ∫ k, D k * m k ∂(R.spec v) := by
  let φ : Lp ℂ 2 (R.spec v) →L[ℂ] ℂ := (innerSL ℂ u).comp (R.fcalc v).toContinuousLinearMap
  let d := (InnerProductSpace.toDual ℂ (Lp ℂ 2 (R.spec v))).symm φ
  refine ⟨fun k => (starRingEnd ℂ) (d k), ?_, fun m hm => ?_⟩
  · refine (Lp.memLp d).of_le (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable d)) (Eventually.of_forall fun k => ?_)
    exact (RCLike.norm_conj _).le
  · have h1 : φ (hm.toLp m) = ⟪d, hm.toLp m⟫_ℂ := (InnerProductSpace.toDual_symm_apply).symm
    have h2 : ⟪u, R.sp v m⟫_ℂ = φ (hm.toLp m) := by rw [R.sp_def hm]; rfl
    rw [h2, h1, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with k hk
    rw [hk, RCLike.inner_apply, mul_comm]

lemma norm_int_exp (ν : Measure ℂ) [IsProbabilityMeasure ν] (k : ℂ) : ‖∫ z, cexp ((⟪k, z⟫_ℝ : ℂ) * I) ∂ν‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)).trans ?_
  simp

lemma int_exp_gam (r : ℝ) (k : ℂ) : ∫ z, cexp ((⟪k, z⟫_ℝ : ℂ) * I) ∂(gam r) = (Real.exp (-(r ^ 2 * ‖k‖ ^ 2 / 2)) : ℝ) := by
  rw [← charFun_gam, charFun_apply]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [real_inner_comm]

lemma exp_meas {δ : ℂ → ℂ} (hm : Measurable δ) : Measurable fun p : ℂ × ℂ => cexp ((⟪δ p.2, p.1⟫_ℝ : ℂ) * I) := by
  have h1 : Measurable fun p : ℂ × ℂ => ⟪δ p.2, p.1⟫_ℝ := (hm.comp measurable_snd).inner measurable_fst
  have h2 : Measurable fun p : ℂ × ℂ => ((⟪δ p.2, p.1⟫_ℝ : ℝ) : ℂ) := Complex.measurable_ofReal.comp h1
  exact Complex.measurable_exp.comp (h2.mul_const I)

lemma fub_int {μ : Measure ℂ} [IsFiniteMeasure μ] {D : ℂ → ℂ} (hD : Integrable D μ) {δ : ℂ → ℂ} (hm : Measurable δ) (r : ℝ) :
    Integrable (fun p : ℂ × ℂ => D p.2 * cexp ((⟪δ p.2, p.1⟫_ℝ : ℂ) * I)) ((gam r).prod μ) := by
  have h2 : Integrable (fun p : ℂ × ℂ => (1 : ℂ) * D p.2) ((gam r).prod μ) := Integrable.mul_prod (integrable_const (1 : ℂ)) hD
  have h3 := h2.bdd_mul (c := 1) (exp_meas hm).aestronglyMeasurable (Eventually.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  refine h3.congr (Eventually.of_forall fun p => ?_)
  simp only; ring

lemma avg_fub {μ : Measure ℂ} [IsFiniteMeasure μ] {D : ℂ → ℂ} (hD : Integrable D μ) {δ : ℂ → ℂ} (hm : Measurable δ) (r : ℝ) :
    ∫ z, ∫ s, D s * cexp ((⟪δ s, z⟫_ℝ : ℂ) * I) ∂μ ∂(gam r) = ∫ s, D s * (Real.exp (-(r ^ 2 * ‖δ s‖ ^ 2 / 2)) : ℝ) ∂μ := by
  rw [integral_integral_swap (fub_int hD hm r)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [integral_const_mul, int_exp_gam]

lemma avg_lim {μ : Measure ℂ} [IsFiniteMeasure μ] {D : ℂ → ℂ} (hD : Integrable D μ) {δ : ℂ → ℂ} (hm : Measurable δ) (h0 : ∀ᵐ s ∂μ, δ s ≠ 0) :
    Tendsto (fun r : ℝ => ∫ s, D s * (Real.exp (-(r ^ 2 * ‖δ s‖ ^ 2 / 2)) : ℝ) ∂μ) atTop (𝓝 0) := by
  have m1 : ∀ r : ℝ, AEStronglyMeasurable (fun s => D s * (Real.exp (-(r ^ 2 * ‖δ s‖ ^ 2 / 2)) : ℝ)) μ := by
    intro r
    have h1 : Measurable fun s => Real.exp (-(r ^ 2 * ‖δ s‖ ^ 2 / 2)) := Real.measurable_exp.comp ((((hm.norm.pow_const 2).const_mul _).div_const 2).neg)
    have h2 : Measurable fun s => ((Real.exp (-(r ^ 2 * ‖δ s‖ ^ 2 / 2)) : ℝ) : ℂ) := Complex.measurable_ofReal.comp h1
    exact hD.aestronglyMeasurable.mul h2.aestronglyMeasurable
  have m2 : ∀ (r : ℝ) s, ‖D s * (Real.exp (-(r ^ 2 * ‖δ s‖ ^ 2 / 2)) : ℝ)‖ ≤ ‖D s‖ := by
    intro r s
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ r ^ 2 * ‖δ s‖ ^ 2 / 2 := by positivity
    linarith
  have m3 : ∀ᵐ s ∂μ, Tendsto (fun r : ℝ => D s * (Real.exp (-(r ^ 2 * ‖δ s‖ ^ 2 / 2)) : ℝ)) atTop (𝓝 0) := by
    filter_upwards [h0] with s hs
    have h1 := tendsto_exp_neg ‖δ s‖
    rw [if_neg (norm_ne_zero_iff.2 hs)] at h1
    have h2 : Tendsto (fun r : ℝ => ((Real.exp (-(r ^ 2 * ‖δ s‖ ^ 2 / 2)) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp h1
    have h3 := h2.const_mul (D s)
    rw [ofReal_zero, mul_zero] at h3
    exact h3
  have lim := tendsto_integral_filter_of_dominated_convergence (fun s => ‖D s‖) (Eventually.of_forall m1) (Eventually.of_forall fun r => Eventually.of_forall (m2 r)) hD.norm m3
  rwa [integral_zero] at lim

/-- averages of `⟪u, e^{iδ(D)·z} v⟫` vanish if `δ ≠ 0` on the spectrum of `v` -/
theorem avg_cross {u v : X} {δ : ℂ → ℂ} (hm : Measurable δ) (h0 : ∀ᵐ s ∂(R.spec v), δ s ≠ 0) :
    Tendsto (fun r : ℝ => ∫ z, ⟪u, R.sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ ∂(gam r)) atTop (𝓝 0) ∧
    ∀ r, Integrable (fun z => ⟪u, R.sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ) (gam r) := by
  obtain ⟨D, hD, hDm⟩ := exists_cross R u v
  have hD1 : Integrable D (R.spec v) := MemLp.integrable (q := 2) one_le_two hD
  have h1 : ∀ z, ⟪u, R.sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ = ∫ s, D s * cexp ((⟪δ s, z⟫_ℝ : ℂ) * I) ∂(R.spec v) := fun z => by
    have mz : Measurable fun s : ℂ => ((z, s) : ℂ × ℂ) := measurable_const.prodMk measurable_id
    have me1 : Measurable fun s : ℂ => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I) := Measurable.comp (g := fun p : ℂ × ℂ => cexp ((⟪δ p.2, p.1⟫_ℝ : ℂ) * I)) (f := fun s : ℂ => ((z, s) : ℂ × ℂ)) (exp_meas hm) mz
    exact hDm _ (MemLp.of_bound me1.aestronglyMeasurable 1 (Eventually.of_forall fun s => (Complex.norm_exp_ofReal_mul_I _).le))
  simp only [h1, avg_fub hD1 hm]
  exact ⟨avg_lim hD1 hm h0, fun r => (fub_int hD1 hm r).integral_prod_left⟩
end Rep

/-! ### The pairing on `ℂ × ℂ` -/
noncomputable def LC : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ)
    (fun p p' q => by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun r p q => by simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring)
    (fun p q q' => by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun r p q => by simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]; ring)
lemma LC_apply (p q : ℂ × ℂ) : LC p q = ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ := rfl
lemma LC_nform : NForm LC := by
  refine ⟨?_, fun v hv h => hv ?_⟩
  · simp only [LC_apply]; fun_prop
  · have h1 := LinearMap.congr_fun h v
    rw [LC_apply, LinearMap.zero_apply] at h1
    have h2 := real_inner_self_nonneg (x := v.1)
    have h3 := real_inner_self_nonneg (x := v.2)
    exact Prod.ext (inner_self_eq_zero.1 (by linarith : ⟪v.1, v.1⟫_ℝ = 0)) (inner_self_eq_zero.1 (by linarith : ⟪v.2, v.2⟫_ℝ = 0))

/-- the pair of wave vectors on a sheet -/
noncomputable def ps (ρ σ ε : ℝ) (s : ℂ) : ℂ × ℂ := (kk ρ σ ε s, ll ρ σ ε s)
lemma ps_meas (ρ σ ε : ℝ) : Measurable (ps ρ σ ε) := (kk_meas ρ σ ε).prodMk (ll_meas ρ σ ε)
lemma eS_gx (ρ σ ε : ℝ) (y z s : ℂ) : eS ρ σ ε y z s = gx LC (y, z) (ps ρ σ ε s) := by
  rw [eS, gx, LC_apply, ps, dsym, dsym]; congr 1; push_cast; ring

section avg
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {ρ σ : ℝ} {b c : Lp ℂ 4 P}

lemma corr_limit2 [ErgodicVAdd ℂ Ω P] (b₁ b₂ c₁ c₂ : Lp ℂ 4 P) :
    Tendsto (fun r : ℝ => ∫ z, ⟪mul4 P b₁ ((R4 P).U z c₁), mul4 P b₂ ((R4 P).U z c₂)⟫_ℂ ∂(gam r)) atTop (𝓝 (⟪incl P b₁, incl P b₂⟫_ℂ * ⟪incl P c₁, incl P c₂⟫_ℂ)) := by
  set B := mul4 P b₁ (star b₂) with hB
  set C := mul4 P (star c₁) c₂ with hC
  have h0 : ∀ z, ⟪mul4 P b₁ ((R4 P).U z c₁), mul4 P b₂ ((R4 P).U z c₂)⟫_ℂ = ⟪B, (R2 P).U z C⟫_ℂ := by
    intro z
    rw [inner_mul_mul, hB, hC, mul4_equiv, R4_star]
  have h1 : ∀ r : ℝ, ∫ z, ⟪B, (R2 P).U z C⟫_ℂ ∂(gam r) = ⟪B, (R2 P).op (gam r) (chr 0) C⟫_ℂ := by
    intro r
    have hc := (R2 P).cont' C
    rw [Rep.op, ← integral_inner]
    · simp only [chr_zero_left, one_smul]
    · simp only [chr_zero_left, one_smul]
      exact bdd_integrable (B := ‖C‖) hc fun z => by rw [LinearIsometry.norm_map]
  simp only [h0, h1]
  have h3 := (tendsto_const_nhds (x := B)).inner (𝕜 := ℂ) ((R2 P).tendsto_atom 0 C)
  rw [atom_zero, inner_const, hB, hC, integral_mul_star, integral_star_mul] at h3
  exact h3

/-- the bilinear form on exponential sums -/
noncomputable def BB (b c : Lp ℂ 4 P) (a : (ℂ × ℂ) →₀ ℂ) (z : ℂ) : Lp ℂ 2 P := a.sum fun x t => t • mul4 P ((R4 P).U x.1 b) ((R4 P).U (x.2 + z) c)

lemma BB_cont (b c : Lp ℂ 4 P) (a : (ℂ × ℂ) →₀ ℂ) : Continuous (BB b c a) := by
  unfold BB Finsupp.sum
  refine continuous_finsetSum _ fun x _ => ?_
  have h1 : Continuous fun z : ℂ => (R4 P).U (x.2 + z) c := ((R4 P).cont' c).comp (continuous_const.add continuous_id)
  have h2 : Continuous fun z : ℂ => mul4 P ((R4 P).U x.1 b) ((R4 P).U (x.2 + z) c) := (mul4 P ((R4 P).U x.1 b)).continuous.comp h1
  exact h2.const_smul (a x)

lemma BB_bdd (b c : Lp ℂ 4 P) (a : (ℂ × ℂ) →₀ ℂ) (z : ℂ) : ‖BB b c a z‖ ≤ ∑ x ∈ a.support, ‖a x‖ * (‖b‖ * ‖c‖) := by
  unfold BB Finsupp.sum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ((mul4_norm_le _ _).trans ?_) (norm_nonneg _)
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map]

lemma gx_int [ErgodicVAdd ℂ Ω P] (b c : Lp ℂ 4 P) (x x' : ℂ × ℂ) : ∫ p, (starRingEnd ℂ) (gx LC x p) * gx LC x' p ∂(((R2 P).spec (incl P b)).prod ((R2 P).spec (incl P c)))
    = ⟪incl P ((R4 P).U x.1 b), incl P ((R4 P).U x'.1 b)⟫_ℂ * ⟪incl P ((R4 P).U x.2 c), incl P ((R4 P).U x'.2 c)⟫_ℂ := by
  rw [corr_incl, corr_incl, charFun_apply, charFun_apply, ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [← gx_neg, ← gx_add, gx, LC_apply, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, inner_add_right, inner_neg_right, inner_sub_right]
  push_cast; ring

/-- averages of the square norm -/
theorem BB_avg [ErgodicVAdd ℂ Ω P] (b c : Lp ℂ 4 P) (a : (ℂ × ℂ) →₀ ℂ) :
    Tendsto (fun r : ℝ => ∫ z, ⟪BB b c a z, BB b c a z⟫_ℂ ∂(gam r)) atTop
      (𝓝 (∫ p, (starRingEnd ℂ) (gtr LC a p) * gtr LC a p ∂(((R2 P).spec (incl P b)).prod ((R2 P).spec (incl P c))))) := by
  have e1 : ∀ z, ⟪BB b c a z, BB b c a z⟫_ℂ = ∑ x ∈ a.support, ∑ x' ∈ a.support, (starRingEnd ℂ) (a x) * a x' *
      ⟪mul4 P ((R4 P).U x.1 b) ((R4 P).U z ((R4 P).U x.2 c)), mul4 P ((R4 P).U x'.1 b) ((R4 P).U z ((R4 P).U x'.2 c))⟫_ℂ := by
    intro z
    simp only [BB, Finsupp.sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [inner_smul_left, inner_smul_right, ← (R4 P).add', ← (R4 P).add', add_comm z, add_comm z]; ring
  have e2 : ∫ p, (starRingEnd ℂ) (gtr LC a p) * gtr LC a p ∂(((R2 P).spec (incl P b)).prod ((R2 P).spec (incl P c)))
      = ∑ x ∈ a.support, ∑ x' ∈ a.support, (starRingEnd ℂ) (a x) * a x' * (⟪incl P ((R4 P).U x.1 b), incl P ((R4 P).U x'.1 b)⟫_ℂ * ⟪incl P ((R4 P).U x.2 c), incl P ((R4 P).U x'.2 c)⟫_ℂ) := by
    have h1 : ∀ p, (starRingEnd ℂ) (gtr LC a p) * gtr LC a p = ∑ x ∈ a.support, ∑ x' ∈ a.support, (starRingEnd ℂ) (a x) * a x' * ((starRingEnd ℂ) (gx LC x p) * gx LC x' p) := by
      intro p
      simp only [gtr, Finsupp.sum, map_sum, map_mul, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
    have hi : ∀ x x' : ℂ × ℂ, Integrable (fun p => (starRingEnd ℂ) (gx LC x p) * gx LC x' p) (((R2 P).spec (incl P b)).prod ((R2 P).spec (incl P c))) := fun x x' =>
      Integrable.of_bound ((Complex.continuous_conj.comp (gx_cont LC_nform x)).mul (gx_cont LC_nform x')).aestronglyMeasurable 1 (Eventually.of_forall fun p => by
        rw [norm_mul, RCLike.norm_conj, gx_norm, gx_norm, one_mul])
    simp only [h1]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun x' _ => (hi x x').const_mul _]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun x' _ => (hi x x').const_mul _]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [integral_const_mul, gx_int]
  have hc : ∀ x x' : ℂ × ℂ, Continuous fun z => ⟪mul4 P ((R4 P).U x.1 b) ((R4 P).U z ((R4 P).U x.2 c)), mul4 P ((R4 P).U x'.1 b) ((R4 P).U z ((R4 P).U x'.2 c))⟫_ℂ := fun x x' =>
    ((mul4 P ((R4 P).U x.1 b)).continuous.comp ((R4 P).cont' _)).inner ((mul4 P ((R4 P).U x'.1 b)).continuous.comp ((R4 P).cont' _))
  have hi : ∀ (r : ℝ) (x x' : ℂ × ℂ), Integrable (fun z => ⟪mul4 P ((R4 P).U x.1 b) ((R4 P).U z ((R4 P).U x.2 c)), mul4 P ((R4 P).U x'.1 b) ((R4 P).U z ((R4 P).U x'.2 c))⟫_ℂ) (gam r) := fun r x x' => by
    refine Integrable.of_bound (hc x x').aestronglyMeasurable ((‖b‖ * ‖c‖) * (‖b‖ * ‖c‖)) (Eventually.of_forall fun z => ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)) <;>
      exact (mul4_norm_le _ _).trans (by simp only [LinearIsometry.norm_map]; exact le_rfl)
  rw [e2]
  simp only [e1]
  have e3 : ∀ r : ℝ, ∫ z, ∑ x ∈ a.support, ∑ x' ∈ a.support, (starRingEnd ℂ) (a x) * a x' *
      ⟪mul4 P ((R4 P).U x.1 b) ((R4 P).U z ((R4 P).U x.2 c)), mul4 P ((R4 P).U x'.1 b) ((R4 P).U z ((R4 P).U x'.2 c))⟫_ℂ ∂(gam r)
      = ∑ x ∈ a.support, ∑ x' ∈ a.support, (starRingEnd ℂ) (a x) * a x' * ∫ z, ⟪mul4 P ((R4 P).U x.1 b) ((R4 P).U z ((R4 P).U x.2 c)), mul4 P ((R4 P).U x'.1 b) ((R4 P).U z ((R4 P).U x'.2 c))⟫_ℂ ∂(gam r) := by
    intro r
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun x' _ => (hi r x x').const_mul _]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun x' _ => (hi r x x').const_mul _]
    refine Finset.sum_congr rfl fun x' _ => integral_const_mul _ _
  simp only [e3]
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun x' _ => (corr_limit2 _ _ _ _).const_mul _
end avg
end Dodecagonal
