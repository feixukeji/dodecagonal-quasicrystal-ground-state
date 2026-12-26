import Dodecagonal.Calculus
import Dodecagonal.Helm

/-! # Smoothing, and derivatives in the functional calculus -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ContDiff

namespace Rep

section map
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {R : Rep X} {S : Rep Y} (A : X →L[ℂ] Y) (hA : ∀ x b, S.U x (A b) = A (R.U x b))
include hA

lemma Smooth.map {b : X} (hb : R.Smooth b) : S.Smooth (A b) := by
  have h : ContDiff ℝ ∞ fun y : ℂ => (A.restrictScalars ℝ) (R.U y b) :=
    ((A.restrictScalars ℝ).contDiff).comp hb
  rw [Rep.Smooth, funext fun y => hA y b]; exact h

lemma Smooth.D_map {b : X} (hb : R.Smooth b) (v : ℂ) : S.D v (A b) = A (R.D v b) := by
  have h1 := (hb.map A hA).hasDerivAt v 0
  have h2 := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hb.hasDerivAt v 0)
  rw [zero_smul, S.zero'] at h1
  rw [zero_smul, R.zero'] at h2
  have e : (fun t : ℝ => S.U (t • v) (A b)) = (A.restrictScalars ℝ) ∘ fun t : ℝ => R.U (t • v) b :=
    funext fun t => hA _ b
  rw [e] at h1
  exact h1.unique h2

end map

section smooth_op
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (R : Rep X)

/-- Averages with smooth compactly supported weights are smooth vectors. -/
theorem smooth_op {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (f : X) :
    R.Smooth (R.op volume (fun y => (b y : ℂ)) f) := by
  have hbi : Integrable b := hb.continuous.integrable_of_hasCompactSupport hc
  have hbi' : Integrable fun y => (b y : ℂ) := hbi.ofReal
  have hc' : HasCompactSupport fun y => b (-y) := hc.comp_homeomorph (Homeomorph.neg ℂ)
  have hb' : ContDiff ℝ ∞ fun y => b (-y) := hb.comp contDiff_neg
  have h := hc'.contDiff_convolution_left (μ := (volume : Measure ℂ)) (n := ⊤)
    (L := ContinuousLinearMap.lsmul ℝ ℝ) hb' ((R.cont' f).locallyIntegrable)
  have e : (fun y : ℂ => R.U y (R.op volume (fun y => (b y : ℂ)) f))
      = MeasureTheory.convolution (fun y => b (-y)) (fun x => R.U x f) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext y
    have h1 : R.U y (∫ x, (b x : ℂ) • R.U x f) = ∫ x, R.U y ((b x : ℂ) • R.U x f) :=
      (((R.U y).toContinuousLinearMap).integral_comp_comm (R.op_integrable hbi' f)).symm
    rw [op, h1, convolution_def, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ContinuousLinearMap.lsmul_apply, map_smul]
    rw [← R.add', ← sub_eq_add_neg]
    exact Complex.coe_smul _ _
  rw [Smooth, e]; exact h

variable {ν : Measure ℂ} [IsFiniteMeasure ν]

/-- Averages over finite measures as operators. -/
noncomputable def avg (ν : Measure ℂ) [IsFiniteMeasure ν] : X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := R.op ν fun _ => 1
      map_add' := R.op_add (integrable_const _)
      map_smul' := fun c f => R.op_smul _ c f } (ν.real Set.univ) fun f => by
        have := R.op_norm_le (ν := ν) (fun _ => 1) f
        simpa using this

lemma avg_apply (f : X) : R.avg ν f = R.op ν (fun _ => 1) f := rfl

lemma avg_U (x : ℂ) (f : X) : R.U x (R.avg ν f) = R.avg ν (R.U x f) := by
  have h := R.U_op ν 0 x f
  have e : chr 0 = fun _ => 1 := funext chr_zero_left
  rw [e] at h; exact h

end smooth_op

section deriv
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)
  {f : X} {m : ℂ → ℂ}

lemma hasDerivAt_conj_chr' (k v : ℂ) :
    HasDerivAt (fun t : ℝ => ex (t • v) k) ((⟪k, v⟫_ℝ : ℂ) * I) 0 := by
  have e : ∀ t : ℝ, ex (t • v) k = cexp ((t : ℂ) * ((⟪k, v⟫_ℝ : ℂ) * I)) := by
    intro t; rw [ex, inner_smul_right]; congr 1; push_cast; ring
  simp only [e]
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * ((⟪k, v⟫_ℝ : ℂ) * I)) (1 * ((⟪k, v⟫_ℝ : ℂ) * I)) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const _
  have h2 := h1.cexp
  simpa using h2

lemma norm_exp_sub_one (s : ℝ) : ‖cexp ((s : ℂ) * I) - 1‖ ≤ |s| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := s)
  rwa [mul_comm, Real.norm_eq_abs] at this

/-- derivatives act as multipliers -/
theorem D_sp (h : MemLp m 2 (R.spec f)) (v : ℂ) (h' : MemLp (fun k => (⟪k, v⟫_ℝ : ℂ) * I * m k) 2 (R.spec f))
    (hs : R.Smooth (R.sp f m)) : R.D v (R.sp f m) = R.sp f fun k => (⟪k, v⟫_ℝ : ℂ) * I * m k := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero).1 (hs.hasDerivAt v 0)
  simp only [zero_add, zero_smul, R.zero'] at h1
  refine tendsto_nhds_unique h1 ?_
  have hm1 : ∀ t : ℝ, MemLp (fun k => ex (t • v) k * m k - m k) 2 (R.spec f) := fun t =>
    (R.ex_mul_memLp (t • v) h).sub h
  have hm2 : ∀ t : ℝ, MemLp (fun k => (t : ℂ)⁻¹ * (ex (t • v) k * m k - m k)) 2 (R.spec f) := fun t =>
    (hm1 t).const_mul _
  have hm3 : ∀ t : ℝ, MemLp (fun k => (t : ℂ)⁻¹ * (ex (t • v) k * m k - m k) - (⟪k, v⟫_ℝ : ℂ) * I * m k) 2 (R.spec f) :=
    fun t => (hm2 t).sub h'
  have e : ∀ t : ℝ, t⁻¹ • (R.U (t • v) (R.sp f m) - R.sp f m)
      = R.sp f fun k => (t : ℂ)⁻¹ * (ex (t • v) k * m k - m k) := by
    intro t
    rw [R.sp_smul (hm1 t), R.sp_sub (R.ex_mul_memLp (t • v) h) h, R.U_sp h]
    rw [← ofReal_inv]; exact (Complex.coe_smul _ _).symm
  simp only [e]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e2 : ∀ t : ℝ, ‖(R.sp f fun k => (t : ℂ)⁻¹ * (ex (t • v) k * m k - m k)) - R.sp f fun k => (⟪k, v⟫_ℝ : ℂ) * I * m k‖ ^ 2
      = ∫ k, ‖(t : ℂ)⁻¹ * (ex (t • v) k * m k - m k) - (⟪k, v⟫_ℝ : ℂ) * I * m k‖ ^ 2 ∂(R.spec f) := by
    intro t
    rw [← R.sp_sub (hm2 t) h', R.norm_sp_sq (hm3 t)]
  have lim : Tendsto (fun t : ℝ => ∫ k, ‖(t : ℂ)⁻¹ * (ex (t • v) k * m k - m k) - (⟪k, v⟫_ℝ : ℂ) * I * m k‖ ^ 2 ∂(R.spec f))
      (𝓝[≠] 0) (𝓝 (∫ _, 0 ∂(R.spec f))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => 4 * ‖(⟪k, v⟫_ℝ : ℂ) * I * m k‖ ^ 2)
      (Eventually.of_forall fun t => ?_) ?_ ((h'.integrable_norm_pow (by norm_num)).const_mul 4)
      (Eventually.of_forall fun k => ?_)
    · exact ((hm2 t).sub h').aestronglyMeasurable.norm.pow 2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun k => ?_
      have ht' : (t : ℝ) ≠ 0 := ht
      rw [Real.norm_of_nonneg (by positivity)]
      have h3 : ‖(t : ℂ)⁻¹ * (ex (t • v) k * m k - m k)‖ ≤ ‖(⟪k, v⟫_ℝ : ℂ) * I * m k‖ := by
        have : (t : ℂ)⁻¹ * (ex (t • v) k * m k - m k) = (t : ℂ)⁻¹ * (ex (t • v) k - 1) * m k := by ring
        rw [this, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_inv, Complex.norm_real,
          Complex.norm_real]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [inv_mul_le_iff₀ (norm_pos_iff.2 ht')]
        have h4 := norm_exp_sub_one ⟪k, t • v⟫_ℝ
        rw [inner_smul_right, abs_mul] at h4
        rw [ex, inner_smul_right]; exact h4
      have h5 := (norm_sub_le ((t : ℂ)⁻¹ * (ex (t • v) k * m k - m k)) ((⟪k, v⟫_ℝ : ℂ) * I * m k)).trans
        (add_le_add_left h3 _)
      calc _ ≤ (‖(⟪k, v⟫_ℝ : ℂ) * I * m k‖ + ‖(⟪k, v⟫_ℝ : ℂ) * I * m k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h5 2
        _ = _ := by ring
    · have h3 := (hasDerivAt_iff_tendsto_slope_zero).1 (hasDerivAt_conj_chr' k v)
      simp only [zero_add] at h3
      have h4 := ((h3.mul_const (m k)).sub_const ((⟪k, v⟫_ℝ : ℂ) * I * m k)).norm.pow 2
      rw [sub_self, norm_zero, zero_pow two_ne_zero] at h4
      refine h4.congr fun t => ?_
      congr 2
      rw [zero_smul, ex_zero, Complex.real_smul]; push_cast; ring
  rw [integral_zero] at lim
  have h6 := lim.congr fun t => (e2 t).symm
  have h7 := h6.sqrt
  rw [Real.sqrt_zero] at h7
  refine h7.congr fun t => ?_
  rw [Real.sqrt_sq (norm_nonneg _)]

end deriv
end Rep
end Dodecagonal
