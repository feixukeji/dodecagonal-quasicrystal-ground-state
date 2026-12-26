import Dodecagonal.Fields
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # Linear flows on tori

Quasiperiodic functions are stationary fields over a torus with a linear flow. -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex UnitAddTorus
open scoped ENNReal InnerProductSpace

/-- The torus `(ℝ/ℤ)^d` with the linear flow of frequencies `b`. -/
def Flow {d : Type*} (_b : d → ℂ) := UnitAddTorus d

namespace Flow
variable {d : Type*} [Fintype d] {b : d → ℂ}

instance : AddCommGroup (Flow b) := inferInstanceAs (AddCommGroup (UnitAddTorus d))
instance : TopologicalSpace (Flow b) := inferInstanceAs (TopologicalSpace (UnitAddTorus d))
instance : IsTopologicalAddGroup (Flow b) := inferInstanceAs (IsTopologicalAddGroup (UnitAddTorus d))
instance : CompactSpace (Flow b) := inferInstanceAs (CompactSpace (UnitAddTorus d))
instance : T2Space (Flow b) := inferInstanceAs (T2Space (UnitAddTorus d))
instance : SecondCountableTopology (Flow b) := inferInstanceAs (SecondCountableTopology (UnitAddTorus d))
instance : MeasurableSpace (Flow b) := inferInstanceAs (MeasurableSpace (UnitAddTorus d))
instance : BorelSpace (Flow b) := inferInstanceAs (BorelSpace (UnitAddTorus d))

variable (b) in
/-- normalized Haar measure on the torus -/
noncomputable def haar : Measure (Flow b) := (Measure.pi fun _ : d => AddCircle.haarAddCircle : Measure (UnitAddTorus d))

instance : IsProbabilityMeasure (haar b) := by
  have h : ∀ _ : d, IsProbabilityMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle) := fun _ => inferInstance
  exact Measure.pi.instIsProbabilityMeasure (μ := fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle))
instance : (haar b).IsAddLeftInvariant := by
  unfold haar; exact inferInstanceAs (Measure.IsAddLeftInvariant (Measure.pi fun _ : d => AddCircle.haarAddCircle))

variable (b) in
/-- translation of the torus corresponding to `x` -/
noncomputable def shift (x : ℂ) : Flow b := fun j => ((⟪b j, x⟫_ℝ / (2 * Real.pi) : ℝ) : UnitAddCircle)

lemma shift_continuous : Continuous (shift b) := by
  refine continuous_pi fun j => ?_
  exact (AddCircle.continuous_mk' 1).comp (by fun_prop)

lemma shift_zero : shift b 0 = 0 := by
  funext j; change ((_ : ℝ) : UnitAddCircle) = 0
  rw [inner_zero_right, zero_div]; rfl

lemma shift_add (x y : ℂ) : shift b (x + y) = shift b x + shift b y := by
  funext j; change ((_ : ℝ) : UnitAddCircle) = ((_ : ℝ) : UnitAddCircle) + ((_ : ℝ) : UnitAddCircle)
  rw [inner_add_right, add_div, AddCircle.coe_add]

noncomputable instance : AddAction ℂ (Flow b) where
  vadd x l := shift b x + l
  zero_vadd l := by change shift b 0 + l = l; rw [shift_zero, zero_add]
  add_vadd x y l := by change shift b (x + y) + l = shift b x + (shift b y + l); rw [shift_add, add_assoc]

lemma vadd_def (x : ℂ) (l : Flow b) : x +ᵥ l = shift b x + l := rfl

instance : ContinuousVAdd ℂ (Flow b) :=
  ⟨by change Continuous fun p : ℂ × Flow b => shift b p.1 + p.2; exact (shift_continuous.comp continuous_fst).add continuous_snd⟩

instance : MeasurableVAdd₂ ℂ (Flow b) := ⟨(continuous_vadd (M := ℂ) (X := Flow b)).measurable⟩

instance : VAddInvariantMeasure ℂ (Flow b) (haar b) :=
  ⟨fun x s _ => measure_preimage_add (haar b) (shift b x) s⟩

/-- The character of the torus with index `n`. -/
noncomputable def ch (n : d → ℤ) (l : Flow b) : ℂ := mFourier n (l : UnitAddTorus d)

lemma ch_continuous (n : d → ℤ) : Continuous (ch n : Flow b → ℂ) := (mFourier n).continuous

lemma ch_add (n m : d → ℤ) (l : Flow b) : ch (n + m) l = ch n l * ch m l := mFourier_add
lemma ch_zero (l : Flow b) : ch 0 l = 1 := by rw [ch, mFourier_zero]; rfl
lemma ch_neg (n : d → ℤ) (l : Flow b) : ch (-n) l = (starRingEnd ℂ) (ch n l) := mFourier_neg

lemma ch_prod (n : d → ℤ) (l : Flow b) : ch n l = ∏ j, ((AddCircle.toCircle (l j) : ℂ)) ^ n j := by
  rw [ch, mFourier]
  simp only [ContinuousMap.coe_mk]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]

lemma ch_norm (n : d → ℤ) (l : Flow b) : ‖ch n l‖ = 1 := by
  rw [ch_prod, norm_prod]
  exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, Circle.norm_coe, one_zpow]

lemma ch_add_right (n : d → ℤ) (l m : Flow b) : ch n (l + m) = ch n l * ch n m := by
  rw [ch_prod, ch_prod, ch_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  change ((AddCircle.toCircle (l j + m j) : Circle) : ℂ) ^ n j = _
  rw [AddCircle.toCircle_add, Circle.coe_mul, mul_zpow]

variable (b) in
/-- the wave vector with index `n` -/
noncomputable def kv (n : d → ℤ) : ℂ := ∑ j, (n j : ℂ) * b j

lemma kv_add (n m : d → ℤ) : kv b (n + m) = kv b n + kv b m := by
  rw [kv, kv, kv, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply]; push_cast; ring

lemma kv_neg (n : d → ℤ) : kv b (-n) = -kv b n := by
  rw [kv, kv, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.neg_apply]; push_cast; ring

lemma kv_zero : kv b 0 = 0 := by simp [kv]

lemma ch_shift (n : d → ℤ) (x : ℂ) : ch n (shift b x) = cexp ((⟪kv b n, x⟫_ℝ : ℂ) * I) := by
  rw [ch_prod, kv, sum_inner]
  push_cast
  rw [Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [shift, AddCircle.toCircle_apply_mk, Circle.coe_exp, ← Complex.exp_int_mul]
  congr 1
  have e : ⟪(n j : ℂ) * b j, x⟫_ℝ = n j * ⟪b j, x⟫_ℝ := by
    have : (n j : ℂ) * b j = (n j : ℝ) • b j := by rw [Complex.real_smul]; push_cast; rfl
    rw [this, real_inner_smul_left]
  rw [e]
  have := Real.pi_ne_zero
  push_cast
  field_simp

lemma ch_vadd (n : d → ℤ) (x : ℂ) (l : Flow b) :
    ch n (x +ᵥ l) = cexp ((⟪kv b n, x⟫_ℝ : ℂ) * I) * ch n l := by
  rw [vadd_def, ch_add_right, ch_shift]

/-- Haar integrals of characters. -/
lemma integral_ch (n : d → ℤ) : ∫ l, ch n l ∂(haar b) = if n = 0 then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.1 (orthonormal_mFourier (d := d))) 0 n
  have e : ∫ l, ch n l ∂(haar b) = ⟪mFourierLp 2 (0 : d → ℤ), mFourierLp 2 n⟫_ℂ := by
    rw [ContinuousMap.inner_toLp]
    refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    simp only [mFourier_zero]
    change ch n l = mFourier n l * (starRingEnd ℂ) 1
    rw [map_one, mul_one]; rfl
  rw [e, h]
  exact if_congr eq_comm rfl rfl

/-- integration as a continuous functional -/
noncomputable def intL (ρ : Measure (Flow b)) [IsFiniteMeasure ρ] : C(UnitAddTorus d, ℂ) →L[ℂ] ℂ :=
  have hi : ∀ g : C(UnitAddTorus d, ℂ), Integrable (fun l : Flow b => g l) ρ := fun g =>
    have hc : Continuous fun l : Flow b => g l := g.continuous
    Integrable.of_bound (C := ‖g‖) hc.aestronglyMeasurable (Eventually.of_forall fun l => g.norm_coe_le_norm l)
  LinearMap.mkContinuous
    { toFun := fun g => ∫ l : Flow b, g l ∂ρ
      map_add' := fun g h => integral_add (hi g) (hi h)
      map_smul' := fun c g => integral_const_mul c _ } (ρ.real Set.univ) fun g => by
        have h := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun l : Flow b => g l) (C := ‖g‖)
          (Eventually.of_forall fun l => g.norm_coe_le_norm l)
        rwa [mul_comm] at h

lemma intL_apply (ρ : Measure (Flow b)) [IsFiniteMeasure ρ] (g : C(UnitAddTorus d, ℂ)) :
    intL ρ g = ∫ l : Flow b, g l ∂ρ := rfl

/-- A finite measure on the torus is determined by its Fourier coefficients. -/
theorem measure_ext {μ ν : Measure (Flow b)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : d → ℤ, ∫ l, ch n l ∂μ = ∫ l, ch n l ∂ν) : μ = ν := by
  have e : intL μ = intL ν := by
    refine ContinuousLinearMap.ext_on (s := Set.range (mFourier (d := d))) ?_ ?_
    · rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact span_mFourier_closure_eq_top
    · rintro _ ⟨n, rfl⟩; exact h n
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  let G : C(UnitAddTorus d, ℂ) := ⟨fun l => ((g l : ℝ) : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have h1 := congrArg (fun T => T G) e
  simp only [intL_apply] at h1
  have h2 : ∀ ρ : Measure (Flow b), ∫ l : Flow b, G l ∂ρ = ((∫ l, g l ∂ρ : ℝ) : ℂ) := fun ρ => integral_complex_ofReal
  rw [h2, h2] at h1
  exact_mod_cast h1

/-- Linear flows with rationally independent frequencies are ergodic. -/
theorem ergodic (hb : ∀ n : d → ℤ, kv b n = 0 → n = 0) : ErgodicVAdd ℂ (Flow b) (haar b) where
  aeconst_of_forall_preimage_vadd_ae_eq {s} hs h := by
    have hz : ∀ n : d → ℤ, n ≠ 0 → ∫ l in s, ch n l ∂(haar b) = 0 := by
      intro n hn
      have hk : kv b n ≠ 0 := fun h0 => hn (hb n h0)
      have h1 : ∀ x : ℂ, ∫ l in s, ch n l ∂(haar b)
          = cexp ((⟪kv b n, x⟫_ℝ : ℂ) * I) * ∫ l in s, ch n l ∂(haar b) := by
        intro x
        have mp : MeasurePreserving (fun l : Flow b => x +ᵥ l) (haar b) (haar b) := measurePreserving_vadd x _
        have h2 := mp.setIntegral_preimage_emb (Homeomorph.vadd x).measurableEmbedding (fun l => ch n l) s
        rw [setIntegral_congr_set (h x)] at h2
        refine h2.symm.trans ?_
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun l => ?_)
        exact ch_vadd n x l
      by_contra h0
      have h2 := h1 ((Real.pi / ‖kv b n‖ ^ 2 : ℝ) • kv b n)
      have h3 : ⟪kv b n, (Real.pi / ‖kv b n‖ ^ 2 : ℝ) • kv b n⟫_ℝ = Real.pi := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        have := norm_ne_zero_iff.2 hk
        field_simp
      rw [h3, Complex.exp_pi_mul_I] at h2
      apply h0
      linear_combination (1 / 2 : ℂ) * h2
    have key : (haar b).restrict s = haar b s • haar b := by
      have : IsFiniteMeasure (haar b s • haar b) := by
        refine ⟨?_⟩
        rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact measure_lt_top _ _
      refine measure_ext fun n => ?_
      rw [integral_smul_measure, integral_ch]
      by_cases hn : n = 0
      · subst hn
        simp only [ch_zero, if_true]
        simp [Measure.real]
      · rw [hz n hn, if_neg hn, smul_zero]
    have h1 : haar b s = haar b s * haar b s := by
      have := congrArg (fun ρ : Measure (Flow b) => ρ s) key
      simpa [Measure.smul_apply] using this
    refine eventuallyConst_set'.2 ?_
    rcases eq_or_ne (haar b s) 0 with h0 | h0
    · left; exact ae_eq_empty.2 h0
    · right
      have h2 : haar b s = 1 := by
        have h3 := measure_ne_top (haar b) s
        have h4 : haar b s * 1 = haar b s * haar b s := by rw [mul_one]; exact h1
        exact ((ENNReal.mul_right_inj h0 h3).1 h4).symm
      rw [ae_eq_univ, prob_compl_eq_zero_iff hs, h2]

end Flow
end Dodecagonal
