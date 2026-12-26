import Dodecagonal.SmAlg

/-! # Averages with Schwartz kernels -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap

section scalar
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]

lemma schwartz_decay (κ : 𝓢(ℂ, E)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖κ x‖ ≤ C * (1 + ‖x‖) ^ (-(3 : ℝ)) := by
  refine ⟨2 ^ 3 * (Finset.Iic ((3, 0) : ℕ × ℕ)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) κ, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (3, 0)) (k := 3) (n := 0) le_rfl le_rfl κ x
  rw [norm_iteratedFDeriv_zero] at h
  have hx : 0 < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]
  exact h

lemma decay_integrable : Integrable (fun x : ℂ => (1 + ‖x‖) ^ (-(3 : ℝ))) :=
  integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)

/-- `∫ g(y) κ(y-x) dy` -/
noncomputable def FK (κ : 𝓢(ℂ, E)) (g : ℂ → ℂ) (x : ℂ) : E := ∫ y, g y • κ (y - x)

lemma decay_shift {x x₀ : ℂ} (hx : x ∈ Metric.ball x₀ 1) (y : ℂ) : (1 + ‖y - x‖) ^ (-(3 : ℝ)) ≤ 8 * (1 + ‖y - x₀‖) ^ (-(3 : ℝ)) := by
  have h1 : 0 < 1 + ‖y - x‖ := by positivity
  have h2 : 0 < 1 + ‖y - x₀‖ := by positivity
  have h3 : 1 + ‖y - x₀‖ ≤ 2 * (1 + ‖y - x‖) := by
    have : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by have := norm_add_le (y - x) (x - x₀); rwa [sub_add_sub_cancel] at this
    have h4 : ‖x - x₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    have := norm_nonneg (y - x); linarith
  rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  calc (1 + ‖y - x₀‖) ^ 3 ≤ (2 * (1 + ‖y - x‖)) ^ 3 := by gcongr
    _ = _ := by ring

variable {g : ℂ → ℂ} {B : ℝ}

lemma FK_integrable (κ : 𝓢(ℂ, E)) (hg : Measurable g) (hB : ∀ y, ‖g y‖ ≤ B) (x : ℂ) : Integrable fun y => g y • κ (y - x) := by
  have h1 : Integrable fun y => κ (y - x) := κ.integrable.comp_sub_right x
  exact h1.bdd_smul B hg.aestronglyMeasurable (Eventually.of_forall hB)

lemma FK_norm_le (κ : 𝓢(ℂ, E)) (hB : ∀ y, ‖g y‖ ≤ B) (x : ℂ) : ‖FK κ g x‖ ≤ B * ∫ y, ‖κ y‖ := by
  have h1 : Integrable fun y => ‖κ (y - x)‖ := κ.integrable.norm.comp_sub_right x
  calc ‖FK κ g x‖ ≤ ∫ y, B * ‖κ (y - x)‖ := norm_integral_le_of_norm_le (h1.const_mul B) (Eventually.of_forall fun y => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))
    _ = B * ∫ y, ‖κ y‖ := by rw [integral_const_mul, integral_sub_right_eq_self (fun y => ‖κ y‖) x]

lemma FK_hasFDerivAt [FiniteDimensional ℝ E] (κ : 𝓢(ℂ, E)) (hg : Measurable g) (hB : ∀ y, ‖g y‖ ≤ B) (x₀ : ℂ) :
    HasFDerivAt (FK κ g) (FK (-(SchwartzMap.fderivCLM ℝ ℂ E κ)) g x₀) x₀ := by
  obtain ⟨C, hC, hd⟩ := schwartz_decay (-(SchwartzMap.fderivCLM ℝ ℂ E κ))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Metric.ball x₀ 1) (F := fun x y => g y • κ (y - x))
    (F' := fun x y => g y • (-(SchwartzMap.fderivCLM ℝ ℂ E κ)) (y - x)) (bound := fun y => B * (C * (8 * (1 + ‖y - x₀‖) ^ (-(3 : ℝ)))))
    (Metric.ball_mem_nhds _ one_pos) ?_ (FK_integrable κ hg hB x₀) (FK_integrable _ hg hB x₀).aestronglyMeasurable ?_ ?_ ?_
  · exact Eventually.of_forall fun x => (FK_integrable κ hg hB x).aestronglyMeasurable
  · refine Eventually.of_forall fun y x hx => ?_
    rw [norm_smul]
    exact mul_le_mul (hB y) ((hd _).trans (mul_le_mul_of_nonneg_left (decay_shift hx y) hC)) (norm_nonneg _) hB0
  · exact (((decay_integrable.comp_sub_right x₀).const_mul 8).const_mul C).const_mul B
  · refine Eventually.of_forall fun y x _ => ?_
    have h1 : HasFDerivAt (fun x => κ (y - x)) ((fderiv ℝ κ (y - x)).comp (-(ContinuousLinearMap.id ℝ ℂ))) x := by
      have h2 : HasFDerivAt (fun x : ℂ => y - x) (-(ContinuousLinearMap.id ℝ ℂ)) x := (hasFDerivAt_id x).const_sub y
      exact (κ.hasFDerivAt (y - x)).comp x h2
    have h3 := h1.const_smul (g y)
    convert h3 using 2
    ext v
    simp [SchwartzMap.fderivCLM_apply]

lemma FK_contDiff (n : ℕ) : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℝ E] [SMulCommClass ℝ ℂ E] (κ : 𝓢(ℂ, E)),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℂ) (B : ℝ), Measurable g → (∀ y, ‖g y‖ ≤ B) → ContDiff ℝ n (FK κ g) ∧ ∀ x, ‖iteratedFDeriv ℝ n (FK κ g) x‖ ≤ B * C := by
  induction n with
  | zero =>
    intro E _ _ _ _ _ _ κ
    refine ⟨∫ y, ‖κ y‖, by positivity, fun g B hg hB => ⟨?_, fun x => ?_⟩⟩
    · exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (FK_hasFDerivAt κ hg hB x).continuousAt)
    · rw [norm_iteratedFDeriv_zero]; exact FK_norm_le κ hB x
  | succ n ih =>
    intro E _ _ _ _ _ _ κ
    obtain ⟨C, hC, h⟩ := ih (ℂ →L[ℝ] E) (-(SchwartzMap.fderivCLM ℝ ℂ E κ))
    refine ⟨C, hC, fun g B hg hB => ?_⟩
    have hf : fderiv ℝ (FK κ g) = FK (-(SchwartzMap.fderivCLM ℝ ℂ E κ)) g := funext fun x => (FK_hasFDerivAt κ hg hB x).fderiv
    obtain ⟨h1, h2⟩ := h g B hg hB
    refine ⟨?_, fun x => ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      exact ⟨fun x => (FK_hasFDerivAt κ hg hB x).differentiableAt, by simp, by rw [hf]; exact h1⟩
    · rw [← norm_iteratedFDeriv_fderiv, hf]; exact h2 x
end scalar

section field
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]

/-- the average with a Schwartz kernel -/
noncomputable def cv (κ : 𝓢(ℂ, ℂ)) (φ : Ω → ℂ) (ω : Ω) : ℂ := ∫ y, κ y * φ (y +ᵥ ω)

/-- bounded measurable functions -/
def Bm (B : ℝ) (φ : Ω → ℂ) : Prop := Measurable φ ∧ ∀ ω, ‖φ ω‖ ≤ B

variable {φ : Ω → ℂ} {B : ℝ}

lemma orb_meas (h : Measurable φ) (ω : Ω) : Measurable fun y : ℂ => φ (y +ᵥ ω) := h.comp (measurable_vadd_const ω)

lemma cv_integrable (κ : 𝓢(ℂ, ℂ)) (h : Bm B φ) (ω : Ω) : Integrable fun y => κ y * φ (y +ᵥ ω) :=
  κ.integrable.mul_bdd (c := B) (orb_meas h.1 ω).aestronglyMeasurable (Eventually.of_forall fun _ => h.2 _)

lemma orbF_cv (κ : 𝓢(ℂ, ℂ)) (φ : Ω → ℂ) (ω : Ω) : orbF (cv κ φ) ω = FK κ (fun y => φ (y +ᵥ ω)) := by
  funext x
  rw [orbF, cv, FK, ← integral_sub_right_eq_self _ x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [vadd_vadd, sub_add_cancel, smul_eq_mul]
  ring

lemma cv_norm_le (κ : 𝓢(ℂ, ℂ)) (h : Bm B φ) (ω : Ω) : ‖cv κ φ ω‖ ≤ B * ∫ y, ‖κ y‖ := by
  have := FK_norm_le κ (g := fun y => φ (y +ᵥ ω)) (B := B) (fun y => h.2 _) 0
  rwa [← orbF_cv, orbF, zero_vadd] at this

lemma cv_meas (κ : 𝓢(ℂ, ℂ)) (h : Measurable φ) : Measurable (cv κ φ) := by
  have h1 : Measurable fun q : Ω × ℂ => κ q.2 * φ (q.2 +ᵥ q.1) := by
    refine (κ.continuous.measurable.comp measurable_snd).mul (h.comp ?_)
    exact measurable_snd.vadd measurable_fst
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem cv_sm (κ : 𝓢(ℂ, ℂ)) (h : Bm B φ) : IsSm (cv κ φ) where
  meas := cv_meas κ h.1
  smooth ω := by
    rw [orbF_cv]
    refine contDiff_iff_forall_nat_le.2 fun n _ => ?_
    exact ((FK_contDiff n ℂ κ).choose_spec.2 _ B (orb_meas h.1 ω) fun _ => h.2 _).1
  bdd n := by
    obtain ⟨C, _, hC⟩ := FK_contDiff n ℂ κ
    refine ⟨B * C, fun ω x => ?_⟩
    rw [orbF_cv]
    exact (hC _ B (orb_meas h.1 ω) fun _ => h.2 _).2 x

/-- minus the derivative of the kernel -/
noncomputable def dk (v : ℂ) (κ : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) := -(SchwartzMap.evalCLM ℝ ℂ ℂ v (SchwartzMap.fderivCLM ℝ ℂ ℂ κ))
lemma dk_apply (v : ℂ) (κ : 𝓢(ℂ, ℂ)) (x : ℂ) : dk v κ x = -(fderiv ℝ κ x v) := by
  rw [dk]; simp [SchwartzMap.fderivCLM_apply]

lemma FK_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E] [SMulCommClass ℝ ℂ E] [FiniteDimensional ℝ E] (κ : 𝓢(ℂ, ℂ →L[ℝ] E)) {g : ℂ → ℂ}
    (hg : Measurable g) (hB : ∀ y, ‖g y‖ ≤ B) (x v : ℂ) : FK κ g x v = ∫ y, g y • (κ (y - x) v) := by
  have h := ContinuousLinearMap.integral_apply (FK_integrable κ hg hB x) v
  exact h

theorem dv_cv (κ : 𝓢(ℂ, ℂ)) (h : Bm B φ) (v : ℂ) : dv v (cv κ φ) = cv (dk v κ) φ := by
  funext ω
  have h1 : orbF (dv v (cv κ φ)) ω 0 = orbF (cv (dk v κ) φ) ω 0 := by
    rw [orbF_dv, orbF_cv, orbF_cv, (FK_hasFDerivAt κ (orb_meas h.1 ω) (fun _ => h.2 _) 0).fderiv, FK_apply _ (orb_meas h.1 ω) (fun _ => h.2 _), FK]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [dk_apply]
    rfl
  rwa [orbF, orbF, zero_vadd] at h1

end field
end Dodecagonal
