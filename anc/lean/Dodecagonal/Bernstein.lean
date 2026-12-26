import Dodecagonal.SpLimit
import Dodecagonal.Fields

/-! # Fields on the unit circle: bounded derivatives and Taylor series -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

/-! ### Gaussian first moments -/

lemma norm_integrable_gam (r : ℝ) : Integrable (fun y : ℂ => ‖y‖) (gam r) := by
  rw [gam, integrable_map_measure (by fun_prop) (by fun_prop)]
  have h : Integrable (fun y : ℂ => ‖y‖) (ProbabilityTheory.stdGaussian ℂ) := by
    have := (ProbabilityTheory.IsGaussian.memLp_id (ProbabilityTheory.stdGaussian ℂ) 1 (by simp)).integrable le_rfl
    exact this.norm
  refine (h.const_mul |r|).congr (Eventually.of_forall fun y => ?_)
  simp [norm_smul]

lemma inner_integrable_gam (r : ℝ) (v : ℂ) : Integrable (fun y : ℂ => ((⟪v, y⟫_ℝ : ℝ) : ℂ)) (gam r) := by
  refine ((norm_integrable_gam r).const_mul ‖v‖).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun y => ?_)
  rw [Complex.norm_real]; exact norm_inner_le_norm v y

/-- the Fourier transform of a linear function times a Gaussian -/
lemma ft_gam_linear (v k : ℂ) : Rep.ft (gam 1) (fun y => ((⟪v, y⟫_ℝ : ℝ) : ℂ)) k
    = (⟪k, v⟫_ℝ : ℂ) * I * (Real.exp (-(‖k‖ ^ 2 / 2)) : ℝ) := by
  let F : ℝ → ℂ → ℂ := fun t y => cexp ((⟪k + t • v, y⟫_ℝ : ℂ) * I)
  let F' : ℝ → ℂ → ℂ := fun t y => cexp ((⟪k + t • v, y⟫_ℝ : ℂ) * I) * ((⟪v, y⟫_ℝ : ℂ) * I)
  have c1 : ∀ t, Continuous (F t) := fun t => by fun_prop
  have c2 : Continuous (F' 0) := by fun_prop
  have b1 : ∀ᵐ y ∂(gam 1), ∀ t ∈ (Set.univ : Set ℝ), ‖F' t y‖ ≤ ‖((⟪v, y⟫_ℝ : ℝ) : ℂ)‖ :=
    Eventually.of_forall fun y t _ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_I, mul_one]
  have d1 : ∀ᵐ y ∂(gam 1), ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (fun t => F t y) (F' t y) t :=
    Eventually.of_forall fun y t _ => by
      have e : HasDerivAt (fun t : ℝ => ((⟪k + t • v, y⟫_ℝ : ℝ) : ℂ) * I) ((⟪v, y⟫_ℝ : ℂ) * I) t := by
        have e1 : HasDerivAt (fun t : ℝ => ⟪k, y⟫_ℝ + t * ⟪v, y⟫_ℝ) (⟪v, y⟫_ℝ) t := by
          simpa using ((hasDerivAt_id t).mul_const ⟪v, y⟫_ℝ).const_add ⟪k, y⟫_ℝ
        have e2 := (e1.ofReal_comp).mul_const I
        refine e2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        simp only [inner_add_left, real_inner_smul_left]
      exact e.cexp
  have i1 : Integrable (F 0) (gam 1) := Integrable.of_bound (C := 1) (c1 0).aestronglyMeasurable
      (Eventually.of_forall fun y => (Complex.norm_exp_ofReal_mul_I _).le)
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gam 1) (𝕜 := ℝ) (F := F) (F' := F')
    (x₀ := 0) (s := Set.univ) (bound := fun y => ‖((⟪v, y⟫_ℝ : ℝ) : ℂ)‖) Filter.univ_mem
    (Eventually.of_forall fun t => (c1 t).aestronglyMeasurable) i1 c2.aestronglyMeasurable b1
    (inner_integrable_gam 1 v).norm d1
  have h2 : ∀ t : ℝ, ∫ y, cexp ((⟪k + t • v, y⟫_ℝ : ℂ) * I) ∂(gam 1) = ((Real.exp (-(‖k + t • v‖ ^ 2 / 2)) : ℝ) : ℂ) := by
    intro t
    have := ft_gam 1 (k + t • v)
    rw [Rep.ft] at this
    simpa using this
  have h3 : HasDerivAt (fun t : ℝ => ((Real.exp (-(‖k + t • v‖ ^ 2 / 2)) : ℝ) : ℂ))
      ((Real.exp (-(‖k‖ ^ 2 / 2)) * (-⟪k, v⟫_ℝ) : ℝ) : ℂ) 0 := by
    have e1 : HasDerivAt (fun t : ℝ => ‖k‖ ^ 2 + 2 * t * ⟪k, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2) (2 * ⟪k, v⟫_ℝ) 0 := by
      have a1 := ((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const ⟪k, v⟫_ℝ
      have a2 := ((hasDerivAt_id (0:ℝ)).pow 2).mul_const (‖v‖ ^ 2)
      have a3 := HasDerivAt.fun_add (a1.const_add (‖k‖ ^ 2)) a2
      refine a3.congr_deriv ?_
      simp
    have e2 : HasDerivAt (fun t : ℝ => -(‖k + t • v‖ ^ 2 / 2)) (-⟪k, v⟫_ℝ) 0 := by
      have := (e1.div_const 2).neg
      refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [Pi.neg_apply]
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have e3 := e2.exp.ofReal_comp
    simpa using e3
  have h4 : HasDerivAt (fun t : ℝ => ∫ y, cexp ((⟪k + t • v, y⟫_ℝ : ℂ) * I) ∂(gam 1))
      (∫ y, cexp ((⟪k + (0:ℝ) • v, y⟫_ℝ : ℂ) * I) * ((⟪v, y⟫_ℝ : ℂ) * I) ∂(gam 1)) 0 := h1.2
  simp only [h2] at h4
  have h5 := h4.unique h3
  simp only [zero_smul, add_zero] at h5
  have h6 : ∫ y, cexp ((⟪k, y⟫_ℝ : ℂ) * I) * ((⟪v, y⟫_ℝ : ℂ) * I) ∂(gam 1)
      = I * Rep.ft (gam 1) (fun y => ((⟪v, y⟫_ℝ : ℝ) : ℂ)) k := by
    rw [Rep.ft, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only; ring
  rw [h6] at h5
  have h7 : I * (I * Rep.ft (gam 1) (fun y => ((⟪v, y⟫_ℝ : ℝ) : ℂ)) k)
      = I * ((Real.exp (-(‖k‖ ^ 2 / 2)) * (-⟪k, v⟫_ℝ) : ℝ) : ℂ) := by rw [h5]
  rw [← mul_assoc, I_mul_I] at h7
  push_cast at h7 ⊢
  linear_combination -h7

namespace Rep

/-- Helmholtz vectors have spectrum on the circle. -/
theorem helm_spec {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}
    {ρ : ℝ} (hρ : 0 ≤ ρ) {b : X} (h : R.Helm ρ b) : ∀ᵐ k ∂(R.spec b), ‖k‖ = ρ := by
  have key : ∀ v : ℂ, MemLp (fun k => dsym v k * (dsym v k * 1)) 2 (R.spec b) ∧
      R.D v (R.D v b) = R.sp b fun k => dsym v k * (dsym v k * 1) := by
    intro v
    have h1 : R.HasD v (R.sp b fun _ => 1) (R.D v b) := by rw [R.sp_one]; exact hasD_of_smooth h.smooth v
    obtain ⟨m1, e1⟩ := HasD.sp R (memLp_const 1) h1
    have h2 := hasD_of_smooth (h.smooth.D v) v
    rw [e1] at h2
    obtain ⟨m2, e2⟩ := HasD.sp R m1 h2
    rw [← e1] at e2
    exact ⟨m2, e2⟩
  obtain ⟨m1, e1⟩ := key 1
  obtain ⟨m2, e2⟩ := key I
  have m3 : MemLp (fun _ : ℂ => -(ρ : ℂ) ^ 2 * 1) 2 (R.spec b) := memLp_const _
  have m4 : MemLp (fun k => dsym 1 k * (dsym 1 k * 1) + dsym I k * (dsym I k * 1)) 2 (R.spec b) := m1.add m2
  have m5 : MemLp (fun k => (dsym 1 k * (dsym 1 k * 1) + dsym I k * (dsym I k * 1)) - -(ρ : ℂ) ^ 2 * 1) 2 (R.spec b) := m4.sub m3
  have h3 : R.sp b (fun k => (dsym 1 k * (dsym 1 k * 1) + dsym I k * (dsym I k * 1)) - -(ρ : ℂ) ^ 2 * 1) = 0 := by
    rw [R.sp_sub m4 m3, R.sp_add m1 m2, ← e1, ← e2, h.eq, R.sp_smul (memLp_const 1), R.sp_one, sub_self]
  have h4 := R.norm_sp_sq m5
  rw [h3, norm_zero, zero_pow two_ne_zero] at h4
  have h5 := (integral_eq_zero_iff_of_nonneg (fun k => by positivity)
    (m5.integrable_norm_pow (by norm_num))).1 h4.symm
  filter_upwards [h5] with k hk
  have h6 : ‖(dsym 1 k * (dsym 1 k * 1) + dsym I k * (dsym I k * 1)) - -(ρ : ℂ) ^ 2 * 1‖ = 0 := by
    have : ‖(dsym 1 k * (dsym 1 k * 1) + dsym I k * (dsym I k * 1)) - -(ρ : ℂ) ^ 2 * 1‖ ^ 2 = 0 := hk
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  rw [norm_eq_zero] at h6
  have e3 : ⟪k, (1:ℂ)⟫_ℝ = k.re := by simp [Complex.inner]
  have e4 : ⟪k, I⟫_ℝ = k.im := by simp [Complex.inner]
  have h7 : ((ρ ^ 2 - (k.re ^ 2 + k.im ^ 2) : ℝ) : ℂ) = 0 := by
    rw [dsym, dsym, e3, e4] at h6
    push_cast
    linear_combination h6 - ((k.re : ℂ) ^ 2 + (k.im : ℂ) ^ 2) * I_sq
  have h8 : ρ ^ 2 - (k.re ^ 2 + k.im ^ 2) = 0 := by exact_mod_cast h7
  have h9 : ‖k‖ ^ 2 = k.re ^ 2 + k.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) hρ).1 (by linarith)

end Rep

section taylor
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- the weight of the derivative operator -/
noncomputable def bw (v y : ℂ) : ℂ := (Real.exp (1 / 2) : ℝ) * ((⟪v, y⟫_ℝ : ℝ) : ℂ)

lemma bw_integrable (v : ℂ) : Integrable (bw v) (gam 1) := (inner_integrable_gam 1 v).const_mul _

variable (P) in
/-- a bounded operator on `L⁴` which agrees with `∂ᵥ` on fields on the unit circle -/
noncomputable def bop (v : ℂ) : Lp ℂ 4 P →L[ℂ] Lp ℂ 4 P :=
  LinearMap.mkContinuous
    { toFun := (R4 P).op (gam 1) (bw v)
      map_add' := (R4 P).op_add (bw_integrable v)
      map_smul' := fun c f => (R4 P).op_smul (bw v) c f } (∫ y, ‖bw v y‖ ∂(gam 1)) ((R4 P).op_norm_le (bw v))

lemma incl_op_gen (ν : Measure ℂ) [IsFiniteMeasure ν] {w : ℂ → ℂ} (hw : Integrable w ν) (f : Lp ℂ 4 P) :
    incl P ((R4 P).op ν w f) = (R2 P).op ν w (incl P f) := incl_op' ν hw f

/-- **Bernstein.** -/
theorem bop_eq {b : Lp ℂ 4 P} (h : (R4 P).Helm 1 b) (v : ℂ) : bop P v b = (R4 P).D v b := by
  apply incl_injective
  have h1 : incl P (bop P v b) = (R2 P).sp (incl P b) (Rep.ft (gam 1) (bw v)) := by
    rw [← (R2 P).op_eq_sp (bw_integrable v)]; exact incl_op_gen (gam 1) (bw_integrable v) b
  have h2 := helm_incl h
  have h3 : (R2 P).HasD v ((R2 P).sp (incl P b) fun _ => 1) (incl P ((R4 P).D v b)) := by
    rw [(R2 P).sp_one, ← D_incl h.smooth]; exact Rep.hasD_of_smooth h2.smooth v
  obtain ⟨m1, e1⟩ := Rep.HasD.sp (R2 P) (memLp_const 1) h3
  rw [h1, e1]
  refine ((R2 P).sp_congr m1 ?_).symm
  filter_upwards [Rep.helm_spec zero_le_one h2] with k hk
  have e2 : Rep.ft (gam 1) (bw v) k = (Real.exp (1 / 2) : ℝ) * Rep.ft (gam 1) (fun y => ((⟪v, y⟫_ℝ : ℝ) : ℂ)) k := by
    rw [Rep.ft, Rep.ft, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [bw]; ring
  rw [e2, ft_gam_linear, hk]
  have e3 : ((Real.exp (1 / 2) : ℝ) : ℂ) * ((Real.exp (-(1 ^ 2 / 2)) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add]; norm_num
  rw [Rep.dsym, mul_one]
  linear_combination -((⟪k, v⟫_ℝ : ℂ) * I) * e3

/-- iterated derivatives -/
noncomputable def Dn (v : ℂ) (b : Lp ℂ 4 P) : ℕ → Lp ℂ 4 P
  | 0 => b
  | n + 1 => (R4 P).D v (Dn v b n)

lemma Dn_helm {ρ : ℝ} {b : Lp ℂ 4 P} (h : (R4 P).Helm ρ b) (v : ℂ) (n : ℕ) : (R4 P).Helm ρ (Dn v b n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.D v

lemma Dn_eq {b : Lp ℂ 4 P} (h : (R4 P).Helm 1 b) (v : ℂ) (n : ℕ) : Dn v b n = (bop P v ^ n) b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Dn, ← bop_eq (Dn_helm h v n), ih, pow_succ']; rfl

lemma incl_Dn {b : Lp ℂ 4 P} (h : (R4 P).Helm 1 b) (v : ℂ) (n : ℕ) :
    MemLp (fun k => Rep.dsym v k ^ n) 2 ((R2 P).spec (incl P b)) ∧
      incl P (Dn v b n) = (R2 P).sp (incl P b) fun k => Rep.dsym v k ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact ⟨memLp_const 1, (R2 P).sp_one.symm⟩
  | succ n ih =>
    obtain ⟨m, e⟩ := ih
    have h1 := Rep.hasD_of_smooth (helm_incl (Dn_helm h v n)).smooth v
    rw [D_incl (Dn_helm h v n).smooth, e] at h1
    obtain ⟨m', e'⟩ := Rep.HasD.sp (R2 P) m h1
    simp only [pow_succ']
    exact ⟨m', e'⟩

lemma Dn_norm {b : Lp ℂ 4 P} (h : (R4 P).Helm 1 b) (v : ℂ) (n : ℕ) : ‖Dn v b n‖ ≤ ‖bop P v‖ ^ n * ‖b‖ := by
  induction n with
  | zero => simp [Dn]
  | succ n ih =>
    rw [Dn, ← bop_eq (Dn_helm h v n), pow_succ', mul_assoc]
    exact ((bop P v).le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- **Taylor's formula** for fields on the unit circle. -/
theorem taylor {b : Lp ℂ 4 P} (h : (R4 P).Helm 1 b) (v : ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • Dn v b n) ((R4 P).U v b) := by
  have hs : Summable fun n : ℕ => ((n.factorial : ℂ)⁻¹) • Dn v b n := by
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial ‖bop P v‖).mul_right ‖b‖) fun n => ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_mul_eq_mul_div, ← div_eq_inv_mul]
    gcongr
    exact Dn_norm h v n
  obtain ⟨g, hg⟩ := hs
  suffices e : g = (R4 P).U v b by rw [← e]; exact hg
  apply incl_injective
  have h1 := ((incl P).hasSum hg).tendsto_sum_nat
  have hm : ∀ N : ℕ, MemLp (fun k => ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * Rep.dsym v k ^ n) 2 ((R2 P).spec (incl P b)) :=
    fun N => memLp_finsetSum _ fun n _ => (incl_Dn h v n).1.const_mul _
  have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, incl P (((n.factorial : ℂ)⁻¹) • Dn v b n)
      = (R2 P).sp (incl P b) fun k => ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * Rep.dsym v k ^ n := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have := (R2 P).sp_smul (f := incl P b) (m := fun _ => 1) (memLp_const 1) 0
      simpa using this.symm
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      rw [(R2 P).sp_add (hm N) ((incl_Dn h v N).1.const_mul _), ih, (R2 P).sp_smul (incl_Dn h v N).1,
        ← (incl_Dn h v N).2, map_smul]
  simp only [Function.comp_def, e] at h1
  obtain ⟨_, h2⟩ := (R2 P).sp_lim (m := ex v) hm h1 (Eventually.of_forall fun k => by
    have := (NormedSpace.expSeries_div_hasSum_exp (Rep.dsym v k)).tendsto_sum_nat
    rw [← Complex.exp_eq_exp_ℂ] at this
    refine this.congr fun N => Finset.sum_congr rfl fun n _ => ?_
    rw [div_eq_inv_mul])
  rw [h2, (R2 P).sp_ex, incl_equiv]

end taylor
end Dodecagonal
