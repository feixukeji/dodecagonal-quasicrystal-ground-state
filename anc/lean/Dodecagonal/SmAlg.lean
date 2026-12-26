import Dodecagonal.Koopman
import Dodecagonal.Forms

/-! # The algebra of bounded functions that are smooth along the orbits -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal

/-- smoothness exponent `C^∞` -/
abbrev sminf : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)
lemma nat_le_sminf (n : ℕ) : (n : WithTop ℕ∞) ≤ sminf := by
  have h : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  exact h

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]

/-- the function along an orbit -/
def orbF (f : Ω → ℂ) (ω : Ω) (x : ℂ) : ℂ := f (x +ᵥ ω)

/-- measurable, smooth along the orbits, all derivatives bounded -/
structure IsSm (f : Ω → ℂ) : Prop where
  meas : Measurable f
  smooth : ∀ ω, ContDiff ℝ sminf (orbF f ω)
  bdd : ∀ n : ℕ, ∃ C : ℝ, ∀ ω x, ‖iteratedFDeriv ℝ n (orbF f ω) x‖ ≤ C

lemma orbF_vadd (f : Ω → ℂ) (y : ℂ) (ω : Ω) (x : ℂ) : orbF f (y +ᵥ ω) x = orbF f ω (x + y) := by rw [orbF, orbF, vadd_vadd]

namespace IsSm
variable {f g : Ω → ℂ}

lemma const (c : ℂ) : IsSm (fun _ : Ω => c) := by
  refine ⟨measurable_const, fun ω => contDiff_const, fun n => ?_⟩
  refine ⟨‖c‖, fun ω x => ?_⟩
  change ‖iteratedFDeriv ℝ n (fun _ : ℂ => c) x‖ ≤ _
  cases n with
  | zero => simp
  | succ n => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]; simp

lemma add (hf : IsSm f) (hg : IsSm g) : IsSm (f + g) := by
  refine ⟨hf.meas.add hg.meas, fun ω => (hf.smooth ω).add (hg.smooth ω), fun n => ?_⟩
  obtain ⟨C, hC⟩ := hf.bdd n
  obtain ⟨D, hD⟩ := hg.bdd n
  refine ⟨C + D, fun ω x => ?_⟩
  have h : iteratedFDeriv ℝ n (orbF (f + g) ω) x = iteratedFDeriv ℝ n (orbF f ω) x + iteratedFDeriv ℝ n (orbF g ω) x :=
    iteratedFDeriv_add_apply ((hf.smooth ω).contDiffAt.of_le (nat_le_sminf n)) ((hg.smooth ω).contDiffAt.of_le (nat_le_sminf n))
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (hC ω x) (hD ω x))

lemma mul (hf : IsSm f) (hg : IsSm g) : IsSm (f * g) := by
  refine ⟨hf.meas.mul hg.meas, fun ω => (hf.smooth ω).mul (hg.smooth ω), fun n => ?_⟩
  choose C hC using hf.bdd
  choose D hD using hg.bdd
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * D (n - i), fun ω x => ?_⟩
  have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := sminf) (hf.smooth ω) (hg.smooth ω) x (n := n) (nat_le_sminf n)
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 := hC i ω x
  have h2 := hD (n - i) ω x
  have h0 : 0 ≤ C i := (norm_nonneg _).trans h1
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)

lemma conj (hf : IsSm f) : IsSm (fun ω => (starRingEnd ℂ) (f ω)) := by
  refine ⟨(Complex.continuous_conj.measurable).comp hf.meas, fun ω => (Complex.conjCLE.contDiff).comp (hf.smooth ω), fun n => ?_⟩
  obtain ⟨C, hC⟩ := hf.bdd n
  refine ⟨C, fun ω x => ?_⟩
  have h := Complex.conjLIE.norm_iteratedFDeriv_comp_left (orbF f ω) x n
  exact (le_of_eq h).trans (hC ω x)

end IsSm

/-- the algebra -/
def smAlg (Ω : Type*) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] : Subalgebra ℂ (Ω → ℂ) where
  carrier := {f | IsSm f}
  mul_mem' := fun h h' => h.mul h'
  add_mem' := fun h h' => h.add h'
  algebraMap_mem' := fun c => IsSm.const c

/-- the derivative along the orbits -/
noncomputable def dv (v : ℂ) (f : Ω → ℂ) (ω : Ω) : ℂ := fderiv ℝ (orbF f ω) 0 v

lemma orbF_dv (v : ℂ) (f : Ω → ℂ) (ω : Ω) (x : ℂ) : orbF (dv v f) ω x = fderiv ℝ (orbF f ω) x v := by
  have h : orbF f (x +ᵥ ω) = fun y => orbF f ω (y + x) := funext fun y => orbF_vadd f x ω y
  change fderiv ℝ (orbF f (x +ᵥ ω)) 0 v = _
  rw [h, fderiv_comp_add_right, zero_add]

namespace IsSm
variable {f g : Ω → ℂ}

lemma diffAt (hf : IsSm f) (ω : Ω) (x : ℂ) : DifferentiableAt ℝ (orbF f ω) x := (hf.smooth ω).differentiable (by simp) x

lemma line (hf : IsSm f) (v : ℂ) (ω : Ω) : HasDerivAt (fun t : ℝ => f ((t • v) +ᵥ ω)) (dv v f ω) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h2 : HasFDerivAt (orbF f ω) (fderiv ℝ (orbF f ω) 0) ((0 : ℝ) • v) := by rw [zero_smul]; exact (hf.diffAt ω 0).hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

lemma quot (hf : IsSm f) (v : ℂ) (ω : Ω) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) • (f (((1 / ((n : ℝ) + 1)) • v) +ᵥ ω) - f ω)) atTop (𝓝 (dv v f ω)) := by
  have h := (hf.line v ω).tendsto_slope_zero_right
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by simp only [Set.mem_Ioi]; positivity⟩
  refine (h.comp h2).congr fun n => ?_
  simp only [Function.comp_apply, zero_add, zero_smul, zero_vadd, one_div, inv_inv]

lemma quot_meas (hf : IsSm f) (v : ℂ) (n : ℕ) : Measurable fun ω => ((n : ℝ) + 1) • (f (((1 / ((n : ℝ) + 1)) • v) +ᵥ ω) - f ω) := by
  have h : Measurable fun ω : Ω => ((1 / ((n : ℝ) + 1)) • v) +ᵥ ω := measurable_const_vadd _
  have h2 : Measurable fun ω : Ω => f (((1 / ((n : ℝ) + 1)) • v) +ᵥ ω) := hf.meas.comp h
  exact (h2.sub hf.meas).const_smul ((n : ℝ) + 1)

lemma dv_meas (hf : IsSm f) (v : ℂ) : Measurable (dv v f) := by
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun ω => ((n : ℝ) + 1) • (f (((1 / ((n : ℝ) + 1)) • v) +ᵥ ω) - f ω)) (fun n => hf.quot_meas v n)
    (tendsto_pi_nhds.2 fun ω => hf.quot v ω)

lemma dv (hf : IsSm f) (v : ℂ) : IsSm (dv v f) := by
  have e : ∀ ω, orbF (Dodecagonal.dv v f) ω = fun x => fderiv ℝ (orbF f ω) x v := fun ω => funext fun x => orbF_dv v f ω x
  refine ⟨hf.dv_meas v, fun ω => ?_, fun n => ?_⟩
  · rw [e]; exact ((hf.smooth ω).fderiv_right (m := sminf) (by simp)).clm_apply contDiff_const
  · obtain ⟨C, hC⟩ := hf.bdd (n + 1)
    refine ⟨‖ContinuousLinearMap.apply ℝ ℂ v‖ * C, fun ω x => ?_⟩
    rw [e]
    have h1 : (fun x => fderiv ℝ (orbF f ω) x v) = (ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ (orbF f ω) := rfl
    have h2 : ContDiffAt ℝ n (fderiv ℝ (orbF f ω)) x := (((hf.smooth ω).fderiv_right (m := sminf) (by simp)).of_le (nat_le_sminf n)).contDiffAt
    rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_left _ h2 le_rfl]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_iteratedFDeriv_fderiv]; exact hC ω x

lemma dv_add (hf : IsSm f) (hg : IsSm g) (v : ℂ) : Dodecagonal.dv v (f + g) = Dodecagonal.dv v f + Dodecagonal.dv v g := by
  funext ω
  have : orbF (f + g) ω = orbF f ω + orbF g ω := rfl
  rw [Dodecagonal.dv, this, fderiv_add (hf.diffAt ω 0) (hg.diffAt ω 0)]; rfl

lemma dv_smul (hf : IsSm f) (c : ℂ) (v : ℂ) : Dodecagonal.dv v (c • f) = c • Dodecagonal.dv v f := by
  funext ω
  have : orbF (c • f) ω = c • orbF f ω := rfl
  rw [Dodecagonal.dv, this, fderiv_const_smul (hf.diffAt ω 0)]; rfl

lemma dv_mul (hf : IsSm f) (hg : IsSm g) (v : ℂ) : Dodecagonal.dv v (f * g) = f * Dodecagonal.dv v g + g * Dodecagonal.dv v f := by
  funext ω
  have : orbF (f * g) ω = orbF f ω * orbF g ω := rfl
  rw [Dodecagonal.dv, this, fderiv_mul (hf.diffAt ω 0) (hg.diffAt ω 0)]
  simp [Dodecagonal.dv, orbF]

lemma dv_conj (hf : IsSm f) (v : ℂ) (ω : Ω) : Dodecagonal.dv v (fun ω => (starRingEnd ℂ) (f ω)) ω = (starRingEnd ℂ) (Dodecagonal.dv v f ω) := by
  have h1 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := orbF f ω 0)).comp (0 : ℂ) (hf.diffAt ω 0).hasFDerivAt
  have h2 : orbF (fun ω => (starRingEnd ℂ) (f ω)) ω = Complex.conjCLE.toContinuousLinearMap ∘ orbF f ω := rfl
  rw [Dodecagonal.dv, h2, h1.fderiv]; rfl

/-- mixed derivatives commute -/
lemma dv_comm (hf : IsSm f) (v w : ℂ) : Dodecagonal.dv v (Dodecagonal.dv w f) = Dodecagonal.dv w (Dodecagonal.dv v f) := by
  funext ω
  have e : ∀ u, orbF (Dodecagonal.dv u f) ω = fun x => fderiv ℝ (orbF f ω) x u := fun u => funext fun x => orbF_dv u f ω x
  have hd : DifferentiableAt ℝ (fderiv ℝ (orbF f ω)) 0 := ((hf.smooth ω).fderiv_right (m := 1) (nat_le_sminf 2)).differentiable (by simp) 0
  have h : ∀ a b, Dodecagonal.dv a (Dodecagonal.dv b f) ω = fderiv ℝ (fderiv ℝ (orbF f ω)) 0 a b := by
    intro a b
    rw [Dodecagonal.dv, e, fderiv_clm_apply hd (differentiableAt_const b)]; simp
  rw [h, h]
  exact ((hf.smooth ω).contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) v w

lemma dv_add_dir (f : Ω → ℂ) (v w : ℂ) : Dodecagonal.dv (v + w) f = Dodecagonal.dv v f + Dodecagonal.dv w f := by
  funext ω; simp [Dodecagonal.dv]

lemma bound (hf : IsSm f) : ∃ C, ∀ ω, ‖f ω‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.bdd 0
  refine ⟨C, fun ω => ?_⟩
  have := hC ω 0
  rwa [norm_iteratedFDeriv_zero, orbF, zero_vadd] at this

variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

lemma integrable (hf : IsSm f) : Integrable f P := by
  obtain ⟨C, hC⟩ := hf.bound
  exact Integrable.of_bound hf.meas.aestronglyMeasurable C (Eventually.of_forall hC)

/-- the mean of a derivative vanishes -/
theorem integral_dv (hf : IsSm f) (v : ℂ) : ∫ ω, Dodecagonal.dv v f ω ∂P = 0 := by
  obtain ⟨C, hC⟩ := hf.bdd 1
  have hb : ∀ (n : ℕ) (ω : Ω), ‖((n : ℝ) + 1) • (f (((1 / ((n : ℝ) + 1)) • v) +ᵥ ω) - f ω)‖ ≤ C * ‖v‖ := by
    intro n ω
    have h1 : ‖orbF f ω ((1 / ((n : ℝ) + 1)) • v) - orbF f ω 0‖ ≤ C * ‖(1 / ((n : ℝ) + 1)) • v - 0‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (fun x _ => hf.diffAt ω x) (fun x _ => by
        rw [← norm_iteratedFDeriv_one]; exact hC ω x) convex_univ (Set.mem_univ _) (Set.mem_univ _)
    rw [orbF, orbF, zero_vadd, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((n : ℝ) + 1) * ‖f (((1 / ((n : ℝ) + 1)) • v) +ᵥ ω) - f ω‖ ≤ ((n : ℝ) + 1) * (C * (1 / ((n : ℝ) + 1) * ‖v‖)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * ‖v‖ := by field_simp
  have hl := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n : ℕ => fun ω => ((n : ℝ) + 1) • (f (((1 / ((n : ℝ) + 1)) • v) +ᵥ ω) - f ω))
    (f := Dodecagonal.dv v f) (fun _ => C * ‖v‖)
    (fun n => (hf.quot_meas v n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall fun ω => hf.quot v ω)
  have h0 : ∀ n : ℕ, ∫ ω, ((n : ℝ) + 1) • (f (((1 / ((n : ℝ) + 1)) • v) +ᵥ ω) - f ω) ∂P = 0 := by
    intro n
    have hi : Integrable (fun ω => f (((1 / ((n : ℝ) + 1)) • v) +ᵥ ω)) P := (mp_vadd P _).integrable_comp_of_integrable hf.integrable
    rw [integral_smul, integral_sub hi hf.integrable, integral_vadd_eq_self, sub_self, smul_zero]
  simp only [h0] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds |>.symm ▸ rfl

end IsSm
/-! ### The derivations `Z` and `W` -/

/-- `a ∂₁ + b ∂₂` as a derivation -/
noncomputable def derL (a b : ℂ) : Derivation ℂ (smAlg Ω) (smAlg Ω) :=
  Derivation.mk' { toFun := fun f => a • ⟨dv 1 f.1, f.2.dv 1⟩ + b • ⟨dv I f.1, f.2.dv I⟩
                   map_add' := fun f g => by
                    apply Subtype.ext
                    change a • dv 1 (f.1 + g.1) + b • dv I (f.1 + g.1) = (a • dv 1 f.1 + b • dv I f.1) + (a • dv 1 g.1 + b • dv I g.1)
                    rw [f.2.dv_add g.2, f.2.dv_add g.2]; module
                   map_smul' := fun c f => by
                    apply Subtype.ext
                    change a • dv 1 (c • f.1) + b • dv I (c • f.1) = c • (a • dv 1 f.1 + b • dv I f.1)
                    rw [f.2.dv_smul, f.2.dv_smul]; module }
    fun f g => by
      apply Subtype.ext
      change a • dv 1 (f.1 * g.1) + b • dv I (f.1 * g.1) = f.1 * (a • dv 1 g.1 + b • dv I g.1) + g.1 * (a • dv 1 f.1 + b • dv I f.1)
      rw [f.2.dv_mul g.2, f.2.dv_mul g.2]
      funext ω
      simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring

lemma derL_coe (a b : ℂ) (f : smAlg Ω) : (derL a b f : smAlg Ω).1 = a • dv 1 f.1 + b • dv I f.1 := rfl

variable (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- the mean -/
noncomputable def meanL : smAlg Ω →ₗ[ℂ] ℂ where
  toFun f := ∫ ω, f.1 ω ∂P
  map_add' f g := integral_add f.2.integrable g.2.integrable
  map_smul' c f := integral_const_mul c f.1

lemma meanL_der (a b : ℂ) (f : smAlg Ω) : meanL P (derL a b f) = 0 := by
  change meanL P (a • (⟨dv 1 f.1, f.2.dv 1⟩ : smAlg Ω) + b • (⟨dv I f.1, f.2.dv I⟩ : smAlg Ω)) = 0
  rw [map_add, map_smul, map_smul]
  have h : ∀ v, meanL P (⟨dv v f.1, f.2.dv v⟩ : smAlg Ω) = 0 := fun v => f.2.integral_dv v
  rw [h, h]; simp

lemma derL_comm (a b c d : ℂ) (f : smAlg Ω) : derL a b (derL c d f) = derL c d (derL a b f) := by
  apply Subtype.ext
  have h1 := f.2.dv 1
  have h2 := f.2.dv I
  have key : ∀ x y v : ℂ, dv v (x • dv 1 f.1 + y • dv I f.1) = x • dv v (dv 1 f.1) + y • dv v (dv I f.1) := by
    intro x y v
    have k1 : IsSm (x • dv 1 f.1) := ((smAlg Ω).smul_mem (show dv 1 f.1 ∈ smAlg Ω from h1) x)
    have k2 : IsSm (y • dv I f.1) := ((smAlg Ω).smul_mem (show dv I f.1 ∈ smAlg Ω from h2) y)
    rw [k1.dv_add k2, h1.dv_smul, h2.dv_smul]
  rw [derL_coe, derL_coe, derL_coe, derL_coe, key, key, key, key, f.2.dv_comm I 1]
  module

/-- the differential algebra of bounded smooth stationary fields -/
noncomputable def fieldTr : DiffTr (smAlg Ω) where
  Z := derL (-I) 1
  W := derL (-I) (-1)
  comm := derL_comm _ _ _ _
  tr := meanL P
  tr_Z := meanL_der P _ _
  tr_W := meanL_der P _ _

end Dodecagonal
