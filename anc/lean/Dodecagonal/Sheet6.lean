import Dodecagonal.Sheet5

/-! # The spectral measures on the sheets are bounded by the product measure -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ContDiff
open Rep

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}
lemma Bmu.fsum {ι : Type*} (S : Finset ι) {m : ι → ℂ → ℂ} (h : ∀ i ∈ S, Bmu (m i)) : Bmu fun k => ∑ i ∈ S, m i k := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Bmu.const 0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma sp_fsum {ι : Type*} (S : Finset ι) {m : ι → ℂ → ℂ} (h : ∀ i ∈ S, Bmu (m i)) (f : X) : R.sp f (fun k => ∑ i ∈ S, m i k) = ∑ i ∈ S, R.sp f (m i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := sp_msmul (R := R) (Bmu.const 1) 0 f
    simpa using this
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [sp_madd (h i (Finset.mem_insert_self i S)) (Bmu.fsum S fun j hj => h j (Finset.mem_insert_of_mem hj)), ih fun j hj => h j (Finset.mem_insert_of_mem hj)]
lemma sp_vfsum {ι : Type*} (S : Finset ι) {m : ℂ → ℂ} (h : Bmu m) (f : ι → X) : R.sp (∑ i ∈ S, f i) m = ∑ i ∈ S, R.sp (f i) m := by
  have := map_sum (R.Tc h) f S
  simpa only [Tc_apply] using this
end Rep

lemma ind_bmu {A : Set ℂ} (h : MeasurableSet A) : Bmu (ind A) :=
  ⟨measurable_const.indicator h, 1, fun k => by unfold ind; by_cases h : k ∈ A <;> simp [h]⟩
lemma ind_norm_le (A : Set ℂ) (k : ℂ) : ‖ind A k‖ ≤ 1 := by unfold ind; by_cases h : k ∈ A <;> simp [h]

lemma eLp_le {E : Type*} [MeasurableSpace E] {μ ν : Measure E} {f : E → ℂ} (h : MemLp f 2 μ) (h' : MemLp f 2 ν) (hi : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ ∫ x, ‖f x‖ ^ 2 ∂ν) :
    eLpNorm f 2 μ ≤ eLpNorm f 2 ν := by
  rw [h.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, h'.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg _) hi (by norm_num))

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {ρ σ : ℝ} {b c : Lp ℂ 4 P}

/-- the localized product is the sum of its parts on the two sheets -/
structure Shp (ρ σ : ℝ) (b c : Lp ℂ 4 P) (A : Set ℂ) (w₁ w₂ : Lp ℂ 2 P) : Prop where
  law : ∀ y z, (R2 P).sp (mul4 P ((R4 P).U y b) ((R4 P).U z c)) (ind A) = (R2 P).sp w₁ (eS ρ σ 1 y z) + (R2 P).sp w₂ (eS ρ σ (-1) y z)
  pos : ∀ᵐ s ∂((R2 P).spec w₂), 0 < wr ρ σ s

lemma eS_shift (ε : ℝ) (y x z s : ℂ) : eS ρ σ ε y (x + z) s = eS ρ σ ε 0 z s * eS ρ σ ε y x s := by
  rw [eS_gx, eS_gx, eS_gx, ← gx_add]; congr 1; ext <;> simp [add_comm]

lemma gtr_ps (ε : ℝ) (a : (ℂ × ℂ) →₀ ℂ) (s : ℂ) : gtr LC a (ps ρ σ ε s) = ∑ x ∈ a.support, a x * eS ρ σ ε x.1 x.2 s := by
  simp only [gtr, Finsupp.sum, eS_gx]
lemma gtr_ps_bmu (ε : ℝ) (a : (ℂ × ℂ) →₀ ℂ) : Bmu fun s => gtr LC a (ps ρ σ ε s) := by
  simp only [gtr_ps]
  exact Bmu.fsum _ fun x _ => (Bmu.const _).mul (eS_bmu ρ σ ε x.1 x.2)

lemma BB_law {A : Set ℂ} (hA : MeasurableSet A) {w₁ w₂ : Lp ℂ 2 P} (h : Shp ρ σ b c A w₁ w₂) (a : (ℂ × ℂ) →₀ ℂ) (z : ℂ) :
    (R2 P).sp (BB b c a z) (ind A) = (R2 P).sp ((R2 P).sp w₁ fun s => gtr LC a (ps ρ σ 1 s)) (eS ρ σ 1 0 z) + (R2 P).sp ((R2 P).sp w₂ fun s => gtr LC a (ps ρ σ (-1) s)) (eS ρ σ (-1) 0 z) := by
  have key : ∀ (ε : ℝ) (w : Lp ℂ 2 P), (R2 P).sp ((R2 P).sp w fun s => gtr LC a (ps ρ σ ε s)) (eS ρ σ ε 0 z) = ∑ x ∈ a.support, a x • (R2 P).sp w (eS ρ σ ε x.1 (x.2 + z)) := by
    intro ε w
    rw [sp_mmul (gtr_ps_bmu ε a) (eS_bmu ρ σ ε 0 z)]
    have : (fun s => eS ρ σ ε 0 z s * gtr LC a (ps ρ σ ε s)) = fun s => ∑ x ∈ a.support, a x * eS ρ σ ε x.1 (x.2 + z) s := by
      funext s; rw [gtr_ps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [eS_shift]; ring
    rw [this, sp_fsum _ fun x _ => (Bmu.const _).mul (eS_bmu ρ σ ε x.1 (x.2 + z))]
    exact Finset.sum_congr rfl fun x _ => sp_msmul (eS_bmu ρ σ ε _ _) _ _
  rw [key, key, ← Finset.sum_add_distrib, BB, Finsupp.sum, sp_vfsum _ (ind_bmu hA)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sp_vsmul _ (ind_bmu hA), h.law, smul_add]

lemma norm_int_eq {w : Lp ℂ 2 P} (ε : ℝ) (a : (ℂ × ℂ) →₀ ℂ) : ∫ p, ‖gtr LC a p‖ ^ 2 ∂(((R2 P).spec w).map (ps ρ σ ε)) = ‖(R2 P).sp w fun s => gtr LC a (ps ρ σ ε s)‖ ^ 2 := by
  have hc : Continuous fun p => ‖gtr LC a p‖ ^ 2 := (gtr_cont LC_nform a).norm.pow 2
  rw [(R2 P).norm_sp_sq ((gtr_ps_bmu ε a).memLp _), integral_map (ps_meas ρ σ ε).aemeasurable hc.aestronglyMeasurable]

theorem lift_le [ErgodicVAdd ℂ Ω P] {A : Set ℂ} (hA : MeasurableSet A) {w₁ w₂ : Lp ℂ 2 P} (h : Shp ρ σ b c A w₁ w₂) :
    ((R2 P).spec w₁).map (ps ρ σ 1) + ((R2 P).spec w₂).map (ps ρ σ (-1)) ≤ ((R2 P).spec (incl P b)).prod ((R2 P).spec (incl P c)) := by
  have i1 : IsFiniteMeasure (((R2 P).spec w₁).map (ps ρ σ 1)) := Measure.isFiniteMeasure_map _ _
  have i2 : IsFiniteMeasure (((R2 P).spec w₂).map (ps ρ σ (-1))) := Measure.isFiniteMeasure_map _ _
  refine Measure.le_iff.2 fun B hB => ?_
  have := le_of_gtr LC_nform (μ := ((R2 P).spec (incl P b)).prod ((R2 P).spec (incl P c))) (ν := ((R2 P).spec w₁).map (ps ρ σ 1) + ((R2 P).spec w₂).map (ps ρ σ (-1))) (C := 1) ENNReal.one_ne_top ?_ B hB
  · simpa using this
  intro a
  rw [one_mul]
  refine eLp_le (gtr_memLp LC_nform a) (gtr_memLp LC_nform a) ?_
  set u := (R2 P).sp w₁ fun s => gtr LC a (ps ρ σ 1 s) with hu
  set v := (R2 P).sp w₂ fun s => gtr LC a (ps ρ σ (-1) s) with hv
  have e0 : ∫ p, ‖gtr LC a p‖ ^ 2 ∂(((R2 P).spec w₁).map (ps ρ σ 1) + ((R2 P).spec w₂).map (ps ρ σ (-1))) = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [integral_add_measure ((gtr_memLp LC_nform a).integrable_norm_pow (by norm_num)) ((gtr_memLp LC_nform a).integrable_norm_pow (by norm_num)), norm_int_eq, norm_int_eq]
  rw [e0]
  -- the cross term
  set δ : ℂ → ℂ := fun s => ll ρ σ (-1) s - ll ρ σ 1 s with hδ
  have hδm : Measurable δ := (ll_meas ρ σ (-1)).sub (ll_meas ρ σ 1)
  have hv0 : ∀ᵐ s ∂((R2 P).spec v), δ s ≠ 0 := by
    have h1 : (R2 P).spec v ≪ (R2 P).spec w₂ := by
      rw [hv, (R2 P).spec_sp ((gtr_ps_bmu (-1) a).memLp _)]; exact withDensity_absolutelyContinuous _ _
    filter_upwards [h1.ae_le h.pos] with s hs
    exact sub_ne_zero.2 (ll_ne hs).symm
  have lim1 := avg_cross (R := R2 P) (u := u) hδm hv0
  have cr : ∀ z, ⟪(R2 P).sp u (eS ρ σ 1 0 z), (R2 P).sp v (eS ρ σ (-1) 0 z)⟫_ℂ = ⟪u, (R2 P).sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ := by
    intro z
    rw [(R2 P).inner_sp_sp (eS_bmu ρ σ 1 0 z) (eS_bmu ρ σ (-1) 0 z)]
    congr 2; funext s
    rw [eS_gx, eS_gx, ← gx_neg, gx, gx, LC_apply, LC_apply, ← Complex.exp_add]
    congr 1
    simp only [ps, hδ, Prod.fst_neg, Prod.snd_neg, neg_zero, inner_zero_right, inner_neg_right, inner_sub_left]
    push_cast; ring
  have low : ∀ z, ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (⟪u, (R2 P).sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ).re ≤ (⟪BB b c a z, BB b c a z⟫_ℂ).re := by
    intro z
    have h1 : ‖(R2 P).sp (BB b c a z) (ind A)‖ ≤ 1 * ‖BB b c a z‖ := norm_sp_le (ind_bmu hA) (ind_norm_le A) _
    rw [one_mul, BB_law hA h a z] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_add_sq (𝕜 := ℂ), sp_unim (eS_bmu ρ σ 1 0 z) (eS_norm ρ σ 1 0 z), sp_unim (eS_bmu ρ σ (-1) 0 z) (eS_norm ρ σ (-1) 0 z), cr z] at h2
    have h3 : (⟪BB b c a z, BB b c a z⟫_ℂ).re = ‖BB b c a z‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h3]
    have h4 : RCLike.re (⟪u, (R2 P).sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ) = (⟪u, (R2 P).sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ).re := rfl
    rw [← hu, ← hv, h4] at h2
    linarith
  -- integrate
  have lim2 := BB_avg b c a
  have iB : ∀ r, Integrable (fun z => ⟪BB b c a z, BB b c a z⟫_ℂ) (gam r) := fun r => by
    refine Integrable.of_bound ((BB_cont b c a).inner (BB_cont b c a)).aestronglyMeasurable ((∑ x ∈ a.support, ‖a x‖ * (‖b‖ * ‖c‖)) * (∑ x ∈ a.support, ‖a x‖ * (‖b‖ * ‖c‖))) (Eventually.of_forall fun z => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (BB_bdd b c a z) (BB_bdd b c a z) (norm_nonneg _) (Finset.sum_nonneg fun x _ => by positivity))
  have low2 : ∀ r : ℝ, ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (∫ z, ⟪u, (R2 P).sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ ∂(gam r)).re ≤ (∫ z, ⟪BB b c a z, BB b c a z⟫_ℂ ∂(gam r)).re := by
    intro r
    have r1 : (∫ z, ⟪u, (R2 P).sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ ∂(gam r)).re = ∫ z, (⟪u, (R2 P).sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ).re ∂(gam r) := (integral_re (lim1.2 r)).symm
    have r2 : (∫ z, ⟪BB b c a z, BB b c a z⟫_ℂ ∂(gam r)).re = ∫ z, (⟪BB b c a z, BB b c a z⟫_ℂ).re ∂(gam r) := (integral_re (iB r)).symm
    have r3 : ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * ∫ z, (⟪u, (R2 P).sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ).re ∂(gam r)
        = ∫ z, (‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (⟪u, (R2 P).sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ).re) ∂(gam r) := by
      have ig : Integrable (fun z => (⟪u, (R2 P).sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ).re) (gam r) := (lim1.2 r).re
      rw [integral_add (integrable_const _) (ig.const_mul 2), integral_const_mul]
      simp
    rw [r1, r2, r3]
    exact integral_mono ((integrable_const _).add ((lim1.2 r).re.const_mul 2)) (iB r).re low
  have t1 : Tendsto (fun r : ℝ => ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (∫ z, ⟪u, (R2 P).sp v fun s => cexp ((⟪δ s, z⟫_ℝ : ℂ) * I)⟫_ℂ ∂(gam r)).re) atTop (𝓝 (‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (0 : ℂ).re)) :=
    (((Complex.continuous_re.tendsto _).comp lim1.1).const_mul 2).const_add _
  have t2 := (Complex.continuous_re.tendsto _).comp lim2
  have fin := le_of_tendsto_of_tendsto' t1 t2 low2
  rw [zero_re, mul_zero, add_zero] at fin
  refine fin.trans (le_of_eq ?_)
  have e3 : ∀ p, (starRingEnd ℂ) (gtr LC a p) * gtr LC a p = ((‖gtr LC a p‖ ^ 2 : ℝ) : ℂ) := fun p => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e3]
  exact congrArg Complex.re (integral_ofReal (𝕜 := ℂ) (μ := ((R2 P).spec (incl P b)).prod ((R2 P).spec (incl P c))) (f := fun p => ‖gtr LC a p‖ ^ 2))
end
end Dodecagonal
