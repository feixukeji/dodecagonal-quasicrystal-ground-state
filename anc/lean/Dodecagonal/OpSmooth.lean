import Dodecagonal.Near
import Dodecagonal.Smoothing
import Dodecagonal.Quartic

/-! # Averages with Schwartz kernels are smooth vectors, and their derivatives -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap ENNReal

section conv
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {g : ℂ → X} {B : ℝ}

/-- `∫ κ(y-x) g(y) dy` -/
noncomputable def CK (κ : 𝓢(ℂ, ℂ)) (g : ℂ → X) (x : ℂ) : X := ∫ y, κ (y - x) • g y

lemma CK_integrable (κ : 𝓢(ℂ, ℂ)) (hg : Continuous g) (hB : ∀ y, ‖g y‖ ≤ B) (x : ℂ) : Integrable fun y => κ (y - x) • g y :=
  (κ.integrable.comp_sub_right x).smul_bdd B hg.aestronglyMeasurable (Eventually.of_forall hB)

/-- `a ↦ (v ↦ c(v) a)` -/
noncomputable def sR (c : ℂ →L[ℝ] ℝ) : X →L[ℝ] (ℂ →L[ℝ] X) :=
  LinearMap.mkContinuous { toFun := fun a => c.smulRight a, map_add' := fun a b => by ext v; simp, map_smul' := fun r a => by ext v; exact smul_comm (c v) r a } ‖c‖ fun a => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖c v • a‖ ≤ _
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (c.le_opNorm v) (norm_nonneg _)).trans_eq (by ring)
/-- the real-linear map with values `a` at `1` and `b` at `i` -/
noncomputable def LL (a b : X) : ℂ →L[ℝ] X := reCLM.smulRight a + imCLM.smulRight b
lemma LL_apply (a b : X) (v : ℂ) : LL a b v = (v.re : ℝ) • a + (v.im : ℝ) • b := rfl
lemma LL_norm (a b : X) : ‖LL a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [LL_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm v) (norm_nonneg _)
  · rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm v) (norm_nonneg _)

lemma dk_fderiv (κ : 𝓢(ℂ, ℂ)) (x v : ℂ) : (v.re : ℝ) • dk 1 κ x + (v.im : ℝ) • dk I κ x = -(fderiv ℝ κ x v) := by
  have h : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by
    simp [Complex.real_smul]
  conv_rhs => rw [h, map_add, map_smul, map_smul]
  rw [dk_apply, dk_apply]; module

lemma CK_hasFDerivAt (κ : 𝓢(ℂ, ℂ)) (hg : Continuous g) (hB : ∀ y, ‖g y‖ ≤ B) (x₀ : ℂ) :
    HasFDerivAt (CK κ g) (LL (CK (dk 1 κ) g x₀) (CK (dk I κ) g x₀)) x₀ := by
  obtain ⟨C, hC, hd⟩ := schwartz_decay (dk 1 κ)
  obtain ⟨C', hC', hd'⟩ := schwartz_decay (dk I κ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have i1 := CK_integrable (dk 1 κ) hg hB x₀
  have i2 := CK_integrable (dk I κ) hg hB x₀
  have e : LL (CK (dk 1 κ) g x₀) (CK (dk I κ) g x₀) = ∫ y, LL (dk 1 κ (y - x₀) • g y) (dk I κ (y - x₀) • g y) := by
    let Ψ : X × X →L[ℝ] (ℂ →L[ℝ] X) :=
      (sR reCLM).comp (ContinuousLinearMap.fst ℝ X X) + (sR imCLM).comp (ContinuousLinearMap.snd ℝ X X)
    have h : ∀ a b, Ψ (a, b) = LL a b := fun a b => rfl
    have h2 := Ψ.integral_comp_comm (i1.prodMk i2)
    simp only [h] at h2
    rw [h2, integral_pair i1 i2]; rfl
  rw [e]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Metric.ball x₀ 1) (F := fun x y => κ (y - x) • g y)
    (F' := fun x y => LL (dk 1 κ (y - x) • g y) (dk I κ (y - x) • g y)) (bound := fun y => (C + C') * B * (8 * (1 + ‖y - x₀‖) ^ (-(3 : ℝ))))
    (Metric.ball_mem_nhds _ one_pos) ?_ (CK_integrable κ hg hB x₀) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => (CK_integrable κ hg hB x).aestronglyMeasurable
  · have c1 : ∀ v, Continuous fun y => dk v κ (y - x₀) • g y := fun v => ((dk v κ).continuous.comp (continuous_id.sub continuous_const)).smul hg
    have : Continuous fun y => LL (dk 1 κ (y - x₀) • g y) (dk I κ (y - x₀) • g y) :=
      ((sR reCLM).continuous.comp (c1 1)).add ((sR imCLM).continuous.comp (c1 I))
    exact this.aestronglyMeasurable
  · refine Eventually.of_forall fun y x hx => (LL_norm _ _).trans ?_
    rw [norm_smul, norm_smul, ← add_mul]
    have h1 := decay_shift hx y
    have h2 : ‖dk 1 κ (y - x)‖ + ‖dk I κ (y - x)‖ ≤ (C + C') * (8 * (1 + ‖y - x₀‖) ^ (-(3 : ℝ))) := by
      rw [add_mul]
      exact add_le_add ((hd _).trans (mul_le_mul_of_nonneg_left h1 hC)) ((hd' _).trans (mul_le_mul_of_nonneg_left h1 hC'))
    refine (mul_le_mul h2 (hB y) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · exact ((decay_integrable.comp_sub_right x₀).const_mul 8).const_mul _
  · refine Eventually.of_forall fun y x _ => ?_
    have h1 : HasFDerivAt (fun x => κ (y - x)) ((fderiv ℝ κ (y - x)).comp (-(ContinuousLinearMap.id ℝ ℂ))) x := by
      have h2 : HasFDerivAt (fun x : ℂ => y - x) (-(ContinuousLinearMap.id ℝ ℂ)) x := (hasFDerivAt_id x).const_sub y
      exact (κ.hasFDerivAt (y - x)).comp x h2
    have h3 := h1.smul_const (g y)
    convert h3 using 1
    ext v
    rw [LL_apply, ← smul_assoc, ← smul_assoc, ← add_smul, dk_fderiv]
    simp

lemma CK_contDiff (hg : Continuous g) (hB : ∀ y, ‖g y‖ ≤ B) (n : ℕ) : ∀ κ : 𝓢(ℂ, ℂ), ContDiff ℝ n (CK κ g) := by
  induction n with
  | zero => exact fun κ => contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (CK_hasFDerivAt κ hg hB x).continuousAt)
  | succ n ih =>
    intro κ
    have hf : fderiv ℝ (CK κ g) = fun x => LL (CK (dk 1 κ) g x) (CK (dk I κ) g x) := funext fun x => (CK_hasFDerivAt κ hg hB x).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (CK_hasFDerivAt κ hg hB x).differentiableAt, by simp, ?_⟩
    rw [hf]
    exact ((sR reCLM).contDiff.comp (ih _)).add ((sR imCLM).contDiff.comp (ih _))
end conv

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (R : Rep X)

lemma U_op_CK (κ : 𝓢(ℂ, ℂ)) (f : X) (x : ℂ) : R.U x (R.op volume κ f) = CK κ (fun y => R.U y f) x := by
  have h1 : R.U x (∫ y, κ y • R.U y f) = ∫ y, R.U x (κ y • R.U y f) :=
    (((R.U x).toContinuousLinearMap).integral_comp_comm (R.op_integrable κ.integrable f)).symm
  rw [op, h1, CK, ← integral_sub_right_eq_self _ x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [map_smul, ← R.add']
  rw [add_sub_cancel]
/-- **averages with Schwartz kernels are smooth** -/
theorem op_smooth (κ : 𝓢(ℂ, ℂ)) (f : X) : R.Smooth (R.op volume κ f) := by
  have h : (fun x => R.U x (R.op volume κ f)) = CK κ (fun y => R.U y f) := funext fun x => R.U_op_CK κ f x
  rw [Smooth, h]
  exact contDiff_iff_forall_nat_le.2 fun n _ => CK_contDiff (R.cont' f) (fun y => ((R.U y).norm_map f).le) n κ
/-- **their derivatives** -/
theorem D_op (κ : 𝓢(ℂ, ℂ)) (f : X) (v : ℂ) : R.D v (R.op volume κ f) = R.op volume (dk v κ) f := by
  have h : (fun x => R.U x (R.op volume κ f)) = CK κ (fun y => R.U y f) := funext fun x => R.U_op_CK κ f x
  have hi : ∀ v, Integrable (fun y => dk v κ y • R.U y f) volume := fun v => R.op_integrable (dk v κ).integrable f
  rw [D, h, (CK_hasFDerivAt κ (R.cont' f) (fun y => ((R.U y).norm_map f).le) 0).fderiv, LL_apply]
  simp only [CK, sub_zero]
  rw [← integral_smul, ← integral_smul, op]
  refine (integral_add ((hi 1).smul v.re) ((hi I).smul v.im)).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Pi.smul_apply]
  rw [← smul_assoc, ← smul_assoc, ← add_smul, dk_fderiv, dk_apply]
end Rep
end Dodecagonal
