import Dodecagonal.Kern
import Dodecagonal.SpectralOp

/-! # Kernels with prescribed Fourier transform -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap InnerProductSpace FourierTransform

open Rep

/-- a smooth cut-off with compact support -/
structure Cut0 where
  f : ℂ → ℂ
  smooth : ContDiff ℝ sminf f
  supp : HasCompactSupport f

namespace Cut0
variable (m : Cut0)

lemma two_pi_ne : (2 * Real.pi) ≠ 0 := by positivity

/-- the kernel whose transform is `m` -/
noncomputable def kr : 𝓢(ℂ, ℂ) :=
  𝓕 (HasCompactSupport.toSchwartzMap (f := fun x : ℂ => m.f ((2 * Real.pi) • x)) (m.supp.comp_smul two_pi_ne) (m.smooth.comp (contDiff_const_smul _)))

lemma kr_apply (y : ℂ) : m.kr y = ∫ p : ℂ, cexp (-(⟪(2 * Real.pi) • p, y⟫_ℝ) * I) * m.f ((2 * Real.pi) • p) := by
  rw [kr, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [HasCompactSupport.toSchwartzMap_toFun, smul_eq_mul]
  rw [inner_smul_left]
  congr 3
  simp

/-- `∫ m(k) e^{-i⟨k,y⟩} dk/(2π)²` -/
lemma kr_apply' (y : ℂ) : m.kr y = ((2 * Real.pi) ^ 2)⁻¹ • ∫ p : ℂ, cexp (-(⟪p, y⟫_ℝ) * I) * m.f p := by
  rw [kr_apply]
  have h := Measure.integral_comp_smul (volume : Measure ℂ) (fun p : ℂ => cexp (-(⟪p, y⟫_ℝ) * I) * m.f p) (2 * Real.pi)
  rw [h, Complex.finrank_real_complex, abs_of_pos (by positivity)]

theorem ft_kr (k : ℂ) : ft volume m.kr k = m.f k := by
  have h : (𝓕⁻ m.kr) ((2 * Real.pi)⁻¹ • k) = m.f k := by
    rw [kr, FourierTransform.fourierInv_fourier_eq, HasCompactSupport.toSchwartzMap_toFun, smul_smul, mul_inv_cancel₀ two_pi_ne, one_smul]
  rw [← h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ft]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm, inner_smul_right, real_inner_comm]
  congr 3
  have := Real.pi_pos
  field_simp

lemma integrable_f : Integrable m.f := m.smooth.continuous.integrable_of_hasCompactSupport m.supp

/-! ### Reproducing kernels -/

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] {φ : Ω → ℂ} {B : ℝ}

lemma cint {κ' κ : ℂ → ℂ} (h' : Integrable κ') (h : Integrable κ) : Integrable (fun q : ℂ × ℂ => κ' q.1 * κ (q.2 - q.1)) (volume.prod volume) :=
  (Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) h' h).swap

/-- averaging twice -/
lemma cv_cv_aux {κ κ' : ℂ → ℂ} (h' : Integrable κ') (hκ : Integrable κ) {φ : ℂ → ℂ} (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B) :
    ∫ y, κ' y * (∫ x, κ (x - y) * φ x) = ∫ x, (∫ y, κ' y * κ (x - y)) * φ x := by
  have h1 : ∀ y, κ' y * (∫ x, κ (x - y) * φ x) = ∫ x, κ' y * κ (x - y) * φ x := by
    intro y
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  rw [integral_congr_ae (Eventually.of_forall h1), integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [integral_mul_const]
  · exact (cint h' hκ).mul_bdd (c := B) (hφ.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun _ => hB _)

lemma cv_shift (κ : 𝓢(ℂ, ℂ)) (φ : Ω → ℂ) (ω : Ω) (y : ℂ) : cv κ φ (y +ᵥ ω) = ∫ x, κ (x - y) * φ (x +ᵥ ω) := by
  have := congrFun (orbF_cv κ φ ω) y
  rw [orbF, FK] at this
  rw [this]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring)

lemma cv_cv (κ κ' : 𝓢(ℂ, ℂ)) (h : Bm B φ) (ω : Ω) : cv κ' (cv κ φ) ω = ∫ x, (∫ y, κ' y * κ (x - y)) * φ (x +ᵥ ω) := by
  rw [cv]
  simp only [cv_shift]
  exact cv_cv_aux κ'.integrable κ.integrable (orb_meas h.1 ω) fun _ => h.2 _

lemma conv_aux {κ κ' f : ℂ → ℂ} {f' : ℂ → ℂ} {a : ℝ} (h' : Integrable κ') (hf : Integrable f) (hκ : ∀ y, κ y = a • ∫ p : ℂ, cexp (-(⟪p, y⟫_ℝ) * I) * f p)
    (hκ' : ∀ k, ft volume κ' k = f' k) {c : ℂ} (hc : ∀ k, f' k * f k = c * f k) (x : ℂ) : ∫ y, κ' y * κ (x - y) = c * κ x := by
  have h1 : ∀ y, κ' y * κ (x - y) = a • ∫ p : ℂ, κ' y * (cexp (⟪p, y⟫_ℝ * I) * (cexp (-(⟪p, x⟫_ℝ) * I) * f p)) := by
    intro y
    rw [hκ, mul_smul_comm, ← integral_const_mul]
    refine congrArg (fun u : ℂ => a • u) (integral_congr_ae (Eventually.of_forall fun p => ?_))
    simp only
    have e : cexp (-(⟪p, x - y⟫_ℝ) * I) = cexp (⟪p, y⟫_ℝ * I) * cexp (-(⟪p, x⟫_ℝ) * I) := by
      rw [inner_sub_right, ← Complex.exp_add]
      refine congrArg cexp ?_
      push_cast; ring
    rw [e]; ring
  rw [integral_congr_ae (Eventually.of_forall h1), integral_smul, integral_integral_swap]
  · rw [hκ, mul_smul_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    have h2 : ∫ y, κ' y * (cexp (⟪p, y⟫_ℝ * I) * (cexp (-(⟪p, x⟫_ℝ) * I) * f p)) = ft volume κ' p * (cexp (-(⟪p, x⟫_ℝ) * I) * f p) := by
      rw [ft, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only; ring
    rw [h2, hκ']
    linear_combination cexp (-(⟪p, x⟫_ℝ) * I) * hc p
  · have h3 : Integrable (fun q : ℂ × ℂ => κ' q.1 * f q.2) (volume.prod volume) := h'.mul_prod hf
    have h4 : (Function.uncurry fun y p : ℂ => κ' y * (cexp (⟪p, y⟫_ℝ * I) * (cexp (-(⟪p, x⟫_ℝ) * I) * f p))) = fun q : ℂ × ℂ => (cexp (⟪q.2, q.1⟫_ℝ * I) * cexp (-(⟪q.2, x⟫_ℝ) * I)) * (κ' q.1 * f q.2) := by
      funext q; simp only [Function.uncurry]; ring
    rw [h4]
    refine h3.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun q => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- if `m' = c` on the support of `m`, averaging with the kernel of `m'` multiplies by `c` -/
lemma kr_conv (m m' : Cut0) {c : ℂ} (hc : ∀ k, m'.f k * m.f k = c * m.f k) (x : ℂ) : ∫ y, m'.kr y * m.kr (x - y) = c * m.kr x :=
  conv_aux m'.kr.integrable m.integrable_f m.kr_apply' m'.ft_kr hc x

theorem cv_rep (m m' : Cut0) {c : ℂ} (hc : ∀ k, m'.f k * m.f k = c * m.f k) (h : Bm B φ) (ω : Ω) : cv m'.kr (cv m.kr φ) ω = c * cv m.kr φ ω := by
  rw [cv_cv _ _ h, cv, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [kr_conv m m' hc]; ring

/-! ### Products -/

lemma triple_aux {κ₁ κ₂ κ₃ f₁ f₂ f₃ : ℂ → ℂ} {a₁ a₂ B₂ : ℝ} (h₃ : Integrable κ₃) (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (m₂ : Measurable κ₂) (b₂ : ∀ x, ‖κ₂ x‖ ≤ B₂)
    (hκ₁ : ∀ y, κ₁ y = a₁ • ∫ p : ℂ, cexp (-(⟪p, y⟫_ℝ) * I) * f₁ p) (hκ₂ : ∀ y, κ₂ y = a₂ • ∫ p : ℂ, cexp (-(⟪p, y⟫_ℝ) * I) * f₂ p)
    (hκ₃ : ∀ k, ft volume κ₃ k = f₃ k) {c : ℂ} (hc : ∀ p s, f₁ p ≠ 0 → f₂ s ≠ 0 → f₃ (p + s) = c) (x z : ℂ) :
    ∫ y, (κ₃ y * κ₂ (z - y)) * κ₁ (x - y) = c * κ₂ z * κ₁ x := by
  have hi : Integrable fun y => κ₃ y * κ₂ (z - y) :=
    h₃.mul_bdd (c := B₂) (m₂.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (Eventually.of_forall fun _ => b₂ _)
  refine conv_aux hi hf₁ hκ₁ (f' := fun p => ft volume (fun y => κ₃ y * κ₂ (z - y)) p) (fun _ => rfl) (fun p => ?_) x
  by_cases hp : f₁ p = 0
  · rw [hp, mul_zero, mul_zero]
  congr 1
  have hi2 : Integrable fun y => κ₃ y * cexp (⟪p, y⟫_ℝ * I) :=
    h₃.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun y => by rw [Complex.norm_exp_ofReal_mul_I])
  have h := conv_aux hi2 hf₂ hκ₂ (f' := fun s => f₃ (p + s)) (fun s => by
    rw [← hκ₃, ft, ft]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [mul_assoc, ← Complex.exp_add, inner_add_left]
    refine congrArg (fun u => κ₃ y * cexp u) ?_
    push_cast; ring) (c := c) (fun s => by
      by_cases hs : f₂ s = 0
      · rw [hs, mul_zero, mul_zero]
      · rw [hc p s hp hs]) z
  rw [← h, ft]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only; ring

lemma prod_aux {κ₁ κ₂ κ₃ φ ψ : ℂ → ℂ} {B B' B₂ : ℝ} {c : ℂ} (h₁ : Integrable κ₁) (h₂ : Integrable κ₂) (h₃ : Integrable κ₃) (m₂ : Measurable κ₂) (b₂ : ∀ x, ‖κ₂ x‖ ≤ B₂)
    (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B) (hψ : Measurable ψ) (hB' : ∀ y, ‖ψ y‖ ≤ B')
    (e₁ : ∀ y, φ y = ∫ x, κ₁ (x - y) * φ x) (e₂ : ∀ y, ψ y = ∫ x, κ₂ (x - y) * ψ x)
    (ht : ∀ x z, ∫ y, (κ₃ y * κ₂ (z - y)) * κ₁ (x - y) = c * κ₂ z * κ₁ x) :
    ∫ y, κ₃ y * (φ y * ψ y) = c * ((∫ x, κ₁ x * φ x) * ∫ x, κ₂ x * ψ x) := by
  have hi : ∀ z, Integrable fun y => κ₃ y * κ₂ (z - y) := fun z =>
    h₃.mul_bdd (c := B₂) (m₂.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (Eventually.of_forall fun _ => b₂ _)
  have h3φ : Integrable fun y => κ₃ y * φ y := h₃.mul_bdd (c := B) hφ.aestronglyMeasurable (Eventually.of_forall hB)
  have s1 : ∫ y, κ₃ y * (φ y * ψ y) = ∫ z, (∫ y, (κ₃ y * φ y) * κ₂ (z - y)) * ψ z := by
    rw [← cv_cv_aux h3φ h₂ hψ hB']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← e₂]; ring
  have s2 : ∀ z, ∫ y, (κ₃ y * φ y) * κ₂ (z - y) = c * κ₂ z * ∫ x, κ₁ x * φ x := by
    intro z
    have e : ∀ y, (κ₃ y * φ y) * κ₂ (z - y) = (κ₃ y * κ₂ (z - y)) * ∫ x, κ₁ (x - y) * φ x := fun y => by rw [← e₁]; ring
    rw [integral_congr_ae (Eventually.of_forall e), cv_cv_aux (hi z) h₁ hφ hB, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ht]; ring
  rw [s1, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [s2]; ring

lemma schwartz_bdd (κ : 𝓢(ℂ, ℂ)) : ∃ C, ∀ x, ‖κ x‖ ≤ C := ⟨_, fun x => κ.norm_le_seminorm ℝ x⟩

/-- **the spectrum of a product**: `c` is the value of `m₃` on the sums -/
theorem cv_prod (m₁ m₂ m₃ : Cut0) {c : ℂ} (hc : ∀ p s, m₁.f p ≠ 0 → m₂.f s ≠ 0 → m₃.f (p + s) = c) {f g : Ω → ℂ} {B B' : ℝ} (hf : Bm B f) (hg : Bm B' g)
    (e₁ : ∀ ω, cv m₁.kr f ω = f ω) (e₂ : ∀ ω, cv m₂.kr g ω = g ω) (ω : Ω) : cv m₃.kr (fun ω => f ω * g ω) ω = c * (f ω * g ω) := by
  obtain ⟨B₂, b₂⟩ := schwartz_bdd m₂.kr
  have h := prod_aux m₁.kr.integrable m₂.kr.integrable m₃.kr.integrable m₂.kr.continuous.measurable b₂ (orb_meas hf.1 ω) (fun _ => hf.2 _) (orb_meas hg.1 ω) (fun _ => hg.2 _)
    (fun y => by rw [← cv_shift, e₁]) (fun y => by rw [← cv_shift, e₂])
    (fun x z => triple_aux m₃.kr.integrable m₁.integrable_f m₂.integrable_f m₂.kr.continuous.measurable b₂ m₁.kr_apply' m₂.kr_apply' m₃.ft_kr hc x z)
  rw [cv, h]
  change c * (cv m₁.kr f ω * cv m₂.kr g ω) = _
  rw [e₁, e₂]

lemma cv_comm (κ κ' : 𝓢(ℂ, ℂ)) (h : Bm B φ) (ω : Ω) : cv κ (cv κ' φ) ω = cv κ' (cv κ φ) ω := by
  rw [cv_cv _ _ h, cv_cv _ _ h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← integral_sub_left_eq_self (fun y => κ' y * κ (x - y)) volume x]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [sub_sub_cancel]; ring

end Cut0
end Dodecagonal
