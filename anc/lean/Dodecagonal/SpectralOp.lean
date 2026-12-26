import Dodecagonal.Spectral

/-! # Averages of translates and the spectral measure -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Real
open scoped ENNReal InnerProductSpace FourierTransform

namespace Rep
/-! ### Averages of translates -/
section averages

/-- Fourier transform of the complex measure `w dν`. -/
noncomputable def ft (ν : Measure ℂ) (w : ℂ → ℂ) (k : ℂ) : ℂ := ∫ y, w y * cexp (⟪k, y⟫_ℝ * I) ∂ν

lemma integrable_mul_char {ν : Measure ℂ} {w : ℂ → ℂ} (hw : Integrable w ν) (k : ℂ) :
    Integrable (fun y => w y * cexp (⟪k, y⟫_ℝ * I)) ν := by
  refine hw.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

lemma ft_continuous {ν : Measure ℂ} {w : ℂ → ℂ} (hw : Integrable w ν) : Continuous (ft ν w) := by
  unfold ft
  refine continuous_of_dominated (bound := fun y => ‖w y‖) (fun k => (integrable_mul_char hw k).1)
    (fun k => Eventually.of_forall fun y => ?_) hw.norm (Eventually.of_forall fun y => by fun_prop)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma ft_norm_le {ν : Measure ℂ} {w : ℂ → ℂ} (k : ℂ) : ‖ft ν w k‖ ≤ ∫ y, ‖w y‖ ∂ν := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Fubini for characters. -/
lemma ft_fubini {ν μ : Measure ℂ} [SFinite ν] [SFinite μ] {u v : ℂ → ℂ} (hu : Integrable u ν)
    (hv : Integrable v μ) :
    ∫ y, u y * ∫ k, v k * cexp (⟪k, y⟫_ℝ * I) ∂μ ∂ν = ∫ k, v k * ft ν u k ∂μ := by
  have h1 : Integrable (fun q : ℂ × ℂ => u q.1 * v q.2 * cexp (⟪q.2, q.1⟫_ℝ * I)) (ν.prod μ) := by
    refine (hu.mul_prod hv).mul_bdd (c := 1) ?_ (Eventually.of_forall fun q => ?_)
    · apply Continuous.aestronglyMeasurable; fun_prop
    · rw [Complex.norm_exp_ofReal_mul_I]
  have e1 : ∀ y, u y * ∫ k, v k * cexp (⟪k, y⟫_ℝ * I) ∂μ
      = ∫ k, u y * v k * cexp (⟪k, y⟫_ℝ * I) ∂μ := fun y => by
    rw [← integral_const_mul]; simp only [mul_assoc]
  simp only [e1]
  rw [integral_integral_swap h1]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [ft]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only; ring

section banach
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : Rep X)

/-- The average `∫ w(y) U_y f dν(y)`. -/
noncomputable def op (ν : Measure ℂ) (w : ℂ → ℂ) (f : X) : X := ∫ y, w y • R.U y f ∂ν

lemma op_integrable {ν : Measure ℂ} {w : ℂ → ℂ} (hw : Integrable w ν) (f : X) :
    Integrable (fun y => w y • R.U y f) ν := by
  refine hw.smul_bdd ‖f‖ (R.cont' f).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [LinearIsometry.norm_map]

lemma op_norm_le {ν : Measure ℂ} (w : ℂ → ℂ) (f : X) : ‖R.op ν w f‖ ≤ (∫ y, ‖w y‖ ∂ν) * ‖f‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [norm_smul, LinearIsometry.norm_map]

lemma op_add {ν : Measure ℂ} {w : ℂ → ℂ} (hw : Integrable w ν) (f g : X) :
    R.op ν w (f + g) = R.op ν w f + R.op ν w g := by
  rw [op, op, op, ← integral_add (R.op_integrable hw f) (R.op_integrable hw g)]
  simp

lemma op_smul {ν : Measure ℂ} (w : ℂ → ℂ) (c : ℂ) (f : X) : R.op ν w (c • f) = c • R.op ν w f := by
  rw [op, op, ← integral_smul]
  simp only [map_smul, smul_comm c]

lemma op_sub {ν : Measure ℂ} {w : ℂ → ℂ} (hw : Integrable w ν) (f g : X) :
    R.op ν w (f - g) = R.op ν w f - R.op ν w g := by
  rw [op, op, op, ← integral_sub (R.op_integrable hw f) (R.op_integrable hw g)]
  simp [smul_sub]

lemma op_weight_add {ν : Measure ℂ} {w v : ℂ → ℂ} (hw : Integrable w ν) (hv : Integrable v ν) (f : X) :
    R.op ν (fun y => w y + v y) f = R.op ν w f + R.op ν v f := by
  rw [op, op, op, ← integral_add (R.op_integrable hw f) (R.op_integrable hv f)]
  simp [add_smul]

lemma op_weight_smul {ν : Measure ℂ} (w : ℂ → ℂ) (c : ℂ) (f : X) :
    R.op ν (fun y => c * w y) f = c • R.op ν w f := by
  rw [op, op, ← integral_smul]
  simp only [mul_smul]

end banach

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)

lemma conj_int (μ : Measure ℂ) (g : ℂ → ℂ) :
    (starRingEnd ℂ) (∫ k, g k ∂μ) = ∫ k, (starRingEnd ℂ) (g k) ∂μ := integral_conj.symm

lemma conj_aux (μ : Measure ℂ) (F : ℂ → ℂ) (x : ℂ) :
    ∫ k, F k * cexp (-(⟪k, x⟫_ℝ) * I) ∂μ
      = (starRingEnd ℂ) (∫ k, (starRingEnd ℂ) (F k) * cexp (⟪k, x⟫_ℝ * I) ∂μ) := by
  rw [conj_int]
  congr 1
  funext k
  have : cexp (-(⟪k, x⟫_ℝ) * I) = (starRingEnd ℂ) (cexp (⟪k, x⟫_ℝ * I)) := by
    rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I]; congr 1; ring
  rw [map_mul, Complex.conj_conj, this]

lemma conj_fubini_aux (ν μ : Measure ℂ) (w F : ℂ → ℂ) :
    ∫ x, (starRingEnd ℂ) (w x) * ∫ k, F k * cexp (-(⟪k, x⟫_ℝ) * I) ∂μ ∂ν
      = (starRingEnd ℂ) (∫ y, w y * ∫ k, (starRingEnd ℂ) (F k) * cexp (⟪k, y⟫_ℝ * I) ∂μ ∂ν) := by
  rw [conj_int]
  have e : ∀ x, (starRingEnd ℂ) (w x) * ∫ k, F k * cexp (-(⟪k, x⟫_ℝ) * I) ∂μ
      = (starRingEnd ℂ) (w x * ∫ k, (starRingEnd ℂ) (F k) * cexp (⟪k, x⟫_ℝ * I) ∂μ) := by
    intro x
    rw [conj_aux μ F x]
    exact (map_mul _ _ _).symm
  exact congrArg (fun G : ℂ → ℂ => ∫ x, G x ∂ν) (funext e)

/-- The spectral formula for inner products of averages. -/
theorem inner_op {ν ν' : Measure ℂ} [SFinite ν] [SFinite ν'] {w w' : ℂ → ℂ} (hw : Integrable w ν)
    (hw' : Integrable w' ν') (f : X) :
    ⟪R.op ν w f, R.op ν' w' f⟫_ℂ = ∫ k, (starRingEnd ℂ) (ft ν w k) * ft ν' w' k ∂(R.spec f) := by
  have i1 := R.op_integrable hw f
  have i2 := R.op_integrable hw' f
  have hft' : Integrable (ft ν' w') (R.spec f) :=
    Integrable.of_bound (ft_continuous hw').aestronglyMeasurable _ (Eventually.of_forall ft_norm_le)
  have h1 : ∀ x, ⟪R.U x f, R.op ν' w' f⟫_ℂ
      = ∫ k, ft ν' w' k * cexp (-(⟪k, x⟫_ℝ) * I) ∂(R.spec f) := by
    intro x
    rw [op, ← integral_inner i2]
    have : ∀ y, ⟪R.U x f, w' y • R.U y f⟫_ℂ
        = w' y * ∫ k, cexp (-(⟪k, x⟫_ℝ) * I) * cexp (⟪k, y⟫_ℝ * I) ∂(R.spec f) := by
      intro y
      rw [inner_smul_right, R.inner_U, ← R.charFun_spec, charFun_apply]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only
      rw [← Complex.exp_add, inner_sub_right]
      congr 1; push_cast; ring
    simp only [this]
    rw [ft_fubini hw' (v := fun k => cexp (-(⟪k, x⟫_ℝ) * I))]
    · simp only [mul_comm]
    · refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun k => ?_)
      · apply Continuous.aestronglyMeasurable; fun_prop
      · rw [← ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have h2 : ⟪R.op ν w f, R.op ν' w' f⟫_ℂ = ∫ x, (starRingEnd ℂ) (w x) * ⟪R.U x f, R.op ν' w' f⟫_ℂ ∂ν := by
    generalize R.op ν' w' f = T
    have : ⟪T, R.op ν w f⟫_ℂ = ∫ x, ⟪T, w x • R.U x f⟫_ℂ ∂ν := (integral_inner i1 T).symm
    rw [← inner_conj_symm, this, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [inner_smul_right, map_mul, inner_conj_symm]
  rw [h2]
  simp only [h1]
  have h3 := ft_fubini (ν := ν) (μ := R.spec f) (u := w) (v := fun k => (starRingEnd ℂ) (ft ν' w' k)) hw
    (conjCLE.integrable_comp_iff.2 hft')
  rw [conj_fubini_aux, h3, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only
  rw [map_mul, Complex.conj_conj]; ring

theorem norm_op_sub_sq {ν ν' : Measure ℂ} [SFinite ν] [SFinite ν'] {w w' : ℂ → ℂ} (hw : Integrable w ν)
    (hw' : Integrable w' ν') (f : X) :
    ‖R.op ν w f - R.op ν' w' f‖ ^ 2 = ∫ k, ‖ft ν w k - ft ν' w' k‖ ^ 2 ∂(R.spec f) := by
  have key : ((‖R.op ν w f - R.op ν' w' f‖ ^ 2 : ℝ) : ℂ)
      = ((∫ k, ‖ft ν w k - ft ν' w' k‖ ^ 2 ∂(R.spec f) : ℝ) : ℂ) := by
    have e := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (R.op ν w f - R.op ν' w' f)
    have i : ∀ {ν₁ ν₂ : Measure ℂ} {w₁ w₂ : ℂ → ℂ}, Integrable w₁ ν₁ → Integrable w₂ ν₂ →
        Integrable (fun k => (starRingEnd ℂ) (ft ν₁ w₁ k) * ft ν₂ w₂ k) (R.spec f) := by
      intro ν₁ ν₂ w₁ w₂ h1 h2
      refine Integrable.of_bound (C := (∫ y, ‖w₁ y‖ ∂ν₁) * (∫ y, ‖w₂ y‖ ∂ν₂)) ?_
        (Eventually.of_forall fun k => ?_)
      · have := ft_continuous h1
        have := ft_continuous h2
        apply Continuous.aestronglyMeasurable
        exact (Complex.continuous_conj.comp (ft_continuous h1)).mul (ft_continuous h2)
      · rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (ft_norm_le k) (ft_norm_le k) (norm_nonneg _)
          (integral_nonneg fun _ => norm_nonneg _)
    have s1 := integral_sub (i hw hw) (i hw hw')
    have s2 := integral_sub (i hw' hw) (i hw' hw')
    have s3 := integral_sub ((i hw hw).sub (i hw hw')) ((i hw' hw).sub (i hw' hw'))
    simp only [Pi.sub_apply] at s3
    rw [inner_sub_left, inner_sub_right, inner_sub_right, R.inner_op hw hw, R.inner_op hw hw',
      R.inner_op hw' hw, R.inner_op hw' hw', ← s1, ← s2, ← s3] at e
    push_cast
    rw [← integral_complex_ofReal]
    refine (e.symm.trans ?_)
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only
    push_cast
    rw [← Complex.conj_mul', map_sub]; ring
  exact_mod_cast key

theorem norm_op_sq {ν : Measure ℂ} [SFinite ν] {w : ℂ → ℂ} (hw : Integrable w ν) (f : X) :
    ‖R.op ν w f‖ ^ 2 = ∫ k, ‖ft ν w k‖ ^ 2 ∂(R.spec f) := by
  have := R.norm_op_sub_sq hw (integrable_zero ℂ ℂ ν) f
  simpa [op, ft] using this

end averages
end Rep
end Dodecagonal

