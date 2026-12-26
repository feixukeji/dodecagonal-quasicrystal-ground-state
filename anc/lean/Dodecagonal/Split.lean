import Dodecagonal.Smoothing
import Dodecagonal.ErgodicBound

/-! # Fields whose spectral measure is carried by the two circles

If the spectral measure of a real field `f ∈ L⁴` is carried by `K = S₁ ∪ S_q`, then `f` is a sum of
two smooth `L⁴` fields solving `Δg = -g` and `Δg = -q² g`. -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

section bump
open scoped ContDiff

/-- a radial bump function -/
noncomputable def bmp (x : ℂ) : ℝ := Real.smoothTransition (1 - 16 * ‖x‖ ^ 2)

lemma bmp_contDiff : ContDiff ℝ ∞ bmp :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

lemma bmp_zero {x : ℂ} (hx : 1 / 4 ≤ ‖x‖) : bmp x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

lemma bmp_nonneg (x : ℂ) : 0 ≤ bmp x := Real.smoothTransition.nonneg _

lemma bmp_support : HasCompactSupport bmp :=
  HasCompactSupport.intro (isCompact_closedBall 0 (1/4)) fun x hx => bmp_zero (by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le)

lemma bmp_integrable : Integrable bmp := bmp_contDiff.continuous.integrable_of_hasCompactSupport bmp_support

lemma bmpC_integrable : Integrable fun y => ((bmp y : ℝ) : ℂ) := bmp_integrable.ofReal

/-- its Fourier transform -/
noncomputable def bft (k : ℂ) : ℂ := Rep.ft volume (fun y => (bmp y : ℂ)) k

lemma bft_radial {k k' : ℂ} (h : ‖k‖ = ‖k'‖) : bft k = bft k' := by
  by_cases h0 : k = 0
  · have : k' = 0 := by rw [← norm_eq_zero, ← h, h0, norm_zero]
    rw [h0, this]
  have hu : k' / k ∈ Submonoid.unitSphere ℂ := by
    rw [Submonoid.unitSphere, Submonoid.mem_mk]
    simp [← h, h0]
  let u : Circle := ⟨k' / k, hu⟩
  have hk : k' = (u : ℂ) * k := by simp [u, h0]
  have hm := (rotation u).measurePreserving
  rw [bft, bft, Rep.ft, Rep.ft]
  rw [← hm.integral_comp (rotation u).toHomeomorph.measurableEmbedding
    (fun y => (bmp y : ℂ) * cexp (⟪k', y⟫_ℝ * I))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [rotation_apply]
  have e1 : bmp ((u : ℂ) * y) = bmp y := by simp [bmp]
  have e2 : ⟪k', (u : ℂ) * y⟫_ℝ = ⟪k, y⟫_ℝ := by
    have h2 := (rotation u).inner_map_map k y
    rw [rotation_apply, rotation_apply] at h2
    rw [hk, h2]
  rw [e1, e2]

lemma bft_ne_zero {k : ℂ} (h : ‖k‖ ≤ 4) : bft k ≠ 0 := by
  have hi := Rep.integrable_mul_char bmpC_integrable k
  have e : (bft k).re = ∫ y, bmp y * Real.cos ⟪k, y⟫_ℝ := by
    have h1 : (bft k).re = ∫ y, ((bmp y : ℂ) * cexp (⟪k, y⟫_ℝ * I)).re := (integral_re hi).symm
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hpos : 0 < ∫ y, bmp y * Real.cos ⟪k, y⟫_ℝ := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0:ℂ)) ?_ ?_ ?_ ?_
    · have := bmp_contDiff.continuous; fun_prop
    · exact bmp_support.mul_right
    · intro y
      by_cases hy : 1 / 4 ≤ ‖y‖
      · simp [bmp_zero hy]
      · push Not at hy
        refine mul_nonneg (bmp_nonneg y) (Real.cos_nonneg_of_mem_Icc ?_)
        have h1 := abs_real_inner_le_norm k y
        have h2 : ‖k‖ * ‖y‖ ≤ 1 := by nlinarith [norm_nonneg k, norm_nonneg y]
        have h3 := abs_le.1 (h1.trans h2)
        have := Real.pi_gt_three
        exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · have : bmp 0 = 1 := by simp [bmp, Real.smoothTransition.one]
      simp [this]
  intro h0
  rw [h0] at e; rw [← e] at hpos; simp at hpos

/-- the two Gaussian profiles separate the circles -/
lemma gauss_det : Real.exp (-(1 ^ 2 * 1 ^ 2 / 2)) * Real.exp (-(2 ^ 2 * q ^ 2 / 2))
    - Real.exp (-(1 ^ 2 * q ^ 2 / 2)) * Real.exp (-(2 ^ 2 * 1 ^ 2 / 2)) ≠ 0 := by
  rw [← Real.exp_add, ← Real.exp_add, sub_ne_zero]
  intro h
  have h1 := Real.exp_injective h
  have h2 : q ^ 2 = 1 := by linarith
  nlinarith [q_gt_one]

/-- Weights `α, β` with prescribed values on the circles. -/
lemma exists_weights (x y : ℂ) : ∃ α β : ℂ,
    α * (Real.exp (-(1 ^ 2 * 1 ^ 2 / 2)) : ℝ) + β * (Real.exp (-(2 ^ 2 * 1 ^ 2 / 2)) : ℝ) = x ∧
    α * (Real.exp (-(1 ^ 2 * q ^ 2 / 2)) : ℝ) + β * (Real.exp (-(2 ^ 2 * q ^ 2 / 2)) : ℝ) = y := by
  have hd := gauss_det
  generalize Real.exp (-(1 ^ 2 * 1 ^ 2 / 2)) = a at *
  generalize Real.exp (-(2 ^ 2 * q ^ 2 / 2)) = d at *
  generalize Real.exp (-(1 ^ 2 * q ^ 2 / 2)) = c at *
  generalize Real.exp (-(2 ^ 2 * 1 ^ 2 / 2)) = b at *
  have hd' : (a : ℂ) * d - c * b ≠ 0 := by exact_mod_cast hd
  refine ⟨(x * d - y * b) / (a * d - c * b), (y * a - x * c) / (a * d - c * b), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd']; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd']; ring

end bump

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- spectral measure of a field -/
noncomputable def specF (f : Lp ℂ 4 P) : Measure ℂ := (R2 P).spec (incl P f)
instance (f : Lp ℂ 4 P) : IsFiniteMeasure (specF f) := by unfold specF; infer_instance

/-- the smoothed field -/
noncomputable def smf (f : Lp ℂ 4 P) : Lp ℂ 4 P := (R4 P).op volume (fun y => (bmp y : ℂ)) f

lemma incl_op' (ν : Measure ℂ) {w : ℂ → ℂ} (hw : Integrable w ν) (f : Lp ℂ 4 P) :
    incl P ((R4 P).op ν w f) = (R2 P).op ν w (incl P f) := by
  have h := (incl P).integral_comp_comm ((R4 P).op_integrable hw f)
  refine h.symm.trans ?_
  rw [Rep.op]
  congr 1; funext y
  rw [map_smul, incl_equiv]

lemma incl_smf (f : Lp ℂ 4 P) : incl P (smf f) = (R2 P).sp (incl P f) bft := by
  have hi := bmpC_integrable
  rw [smf, incl_op' _ hi, (R2 P).op_eq_sp hi]; rfl

lemma bft_memLp (f : Lp ℂ 4 P) : MemLp bft 2 ((R2 P).spec (incl P f)) := by
  have := (R2 P).ft_memLp (f := incl P f) (m := fun _ => 1) bmpC_integrable (memLp_const 1)
  simp only [mul_one] at this
  exact this

/-- the smooth field with symbol `(α e^{-|k|²/2} + β e^{-2|k|²}) b̂(k)` -/
noncomputable def gfield (α β : ℂ) (f : Lp ℂ 4 P) : Lp ℂ 4 P :=
  α • (R4 P).avg (gam 1) (smf f) + β • (R4 P).avg (gam 2) (smf f)

lemma gfield_smooth (α β : ℂ) (f : Lp ℂ 4 P) : (R4 P).Smooth (gfield α β f) := by
  have h0 : (R4 P).Smooth (smf f) := (R4 P).smooth_op bmp_contDiff bmp_support f
  exact ((h0.map ((R4 P).avg (gam 1)) fun x b => (R4 P).avg_U x b).smul α).add
    ((h0.map ((R4 P).avg (gam 2)) fun x b => (R4 P).avg_U x b).smul β)

/-- its symbol -/
noncomputable def gsym (α β : ℂ) (k : ℂ) : ℂ :=
  α * ((Real.exp (-(1 ^ 2 * ‖k‖ ^ 2 / 2)) : ℝ) * bft k) + β * ((Real.exp (-(2 ^ 2 * ‖k‖ ^ 2 / 2)) : ℝ) * bft k)

lemma gsym_memLp (α β : ℂ) (f : Lp ℂ 4 P) : MemLp (gsym α β) 2 ((R2 P).spec (incl P f)) := by
  have h := fun r : ℝ => (R2 P).ft_memLp (ν := gam r) (w := fun _ => 1) (integrable_const 1) (bft_memLp f)
  simp only [ft_gam] at h
  exact ((h 1).const_mul α).add ((h 2).const_mul β)

lemma incl_gfield (α β : ℂ) (f : Lp ℂ 4 P) : incl P (gfield α β f) = (R2 P).sp (incl P f) (gsym α β) := by
  have h := fun r : ℝ => (R2 P).ft_memLp (ν := gam r) (w := fun _ => 1) (integrable_const 1) (bft_memLp f)
  have e : ∀ r : ℝ, incl P ((R4 P).avg (gam r) (smf f))
      = (R2 P).sp (incl P f) fun k => (Real.exp (-(r ^ 2 * ‖k‖ ^ 2 / 2)) : ℝ) * bft k := by
    intro r
    rw [Rep.avg_apply, incl_op' _ (integrable_const 1), incl_smf, (R2 P).op_sp (integrable_const 1) (bft_memLp f)]
    simp only [ft_gam]
  simp only [ft_gam] at h
  rw [gfield, map_add, map_smul, map_smul, e, e, ← (R2 P).sp_smul (h 1), ← (R2 P).sp_smul (h 2),
    ← (R2 P).sp_add ((h 1).const_mul α) ((h 2).const_mul β)]
  rfl

/-- A smooth field whose symbol vanishes off a circle solves the Helmholtz equation. -/
lemma helm_of_symbol {ρ : ℝ} {f g : Lp ℂ 4 P} (hg : (R4 P).Smooth g) {m : ℂ → ℂ}
    (hm : MemLp m 2 ((R2 P).spec (incl P f))) (e : incl P g = (R2 P).sp (incl P f) m)
    (h0 : ∀ k, ‖k‖ ≠ ρ → m k = 0) : (R4 P).Helm ρ g := by
  refine ⟨hg, incl_injective ?_⟩
  have hsm := smooth_incl hg
  have hb : ∀ (m : ℂ → ℂ), MemLp m 2 ((R2 P).spec (incl P f)) → (∀ k, ‖k‖ ≠ ρ → m k = 0) → ∀ v : ℂ,
      MemLp (fun k => (⟪k, v⟫_ℝ : ℂ) * I * m k) 2 ((R2 P).spec (incl P f)) := by
    intro m hm h0 v
    refine MemLp.of_le_mul (c := |ρ| * ‖v‖) hm ?_ (Eventually.of_forall fun k => ?_)
    · refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)) hm.aestronglyMeasurable
    · by_cases hk : ‖k‖ = ρ
      · rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [← hk, abs_norm]; exact abs_real_inner_le_norm k v
      · rw [h0 k hk]; simp
  have d1 : ∀ v, (R2 P).D v (incl P g) = (R2 P).sp (incl P f) fun k => (⟪k, v⟫_ℝ : ℂ) * I * m k := by
    intro v
    rw [e] at hsm ⊢
    exact (R2 P).D_sp hm v (hb m hm h0 v) hsm
  have h0' : ∀ v k, ‖k‖ ≠ ρ → (⟪k, v⟫_ℝ : ℂ) * I * m k = 0 := fun v k hk => by rw [h0 k hk, mul_zero]
  have d2 : ∀ v, (R2 P).D v ((R2 P).D v (incl P g))
      = (R2 P).sp (incl P f) fun k => (⟪k, v⟫_ℝ : ℂ) * I * ((⟪k, v⟫_ℝ : ℂ) * I * m k) := by
    intro v
    have hs2 := hsm.D v
    rw [d1 v] at hs2 ⊢
    exact (R2 P).D_sp (hb m hm h0 v) v (hb _ (hb m hm h0 v) (h0' v) v) hs2
  rw [map_add, ← D_incl (hg.D 1), ← D_incl hg, ← D_incl (hg.D I), ← D_incl hg, d2, d2, map_smul, e,
    ← (R2 P).sp_add (hb _ (hb m hm h0 1) (h0' 1) 1) (hb _ (hb m hm h0 I) (h0' I) I), ← (R2 P).sp_smul hm]
  congr 1
  funext k
  by_cases hk : ‖k‖ = ρ
  · have e1 : ⟪k, (1:ℂ)⟫_ℝ = k.re := by simp [Complex.inner]
    have e2 : ⟪k, I⟫_ℝ = k.im := by simp [Complex.inner]
    have e3 : (ρ : ℂ) ^ 2 = (k.re : ℂ) ^ 2 + (k.im : ℂ) ^ 2 := by
      rw [← hk, ← ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; push_cast; ring
    rw [e1, e2, e3]
    linear_combination ((k.re : ℂ) ^ 2 + (k.im : ℂ) ^ 2) * m k * I_sq
  · rw [h0 k hk]; ring

lemma norm_le_four {k : ℂ} (hk : k ∈ Kset) : ‖k‖ ≤ 4 := by
  have hq : q ≤ 4 := by
    have h1 := q_sq
    have h2 := sqrt3_lt
    unfold Q at h1
    nlinarith [q_pos]
  rcases hk with h | h <;> rw [h] <;> linarith

/-- **Splitting.** A real `L⁴` field with spectral measure carried by the two circles. -/
theorem exists_kfield {f : Lp ℂ 4 P} (hr : star f = f) (hK : ∀ᵐ k ∂(specF f), k ∈ Kset) :
    ∃ g : Bool → Lp ℂ 4 P, KField P f g := by
  have hK' : ∀ᵐ k ∂((R2 P).spec (incl P f)), k ∈ Kset := hK
  obtain ⟨α, β, h1, h2⟩ := exists_weights (bft 1)⁻¹ 0
  obtain ⟨α', β', h1', h2'⟩ := exists_weights 0 (bft q)⁻¹
  have n1 : bft 1 ≠ 0 := bft_ne_zero (by simp)
  have nq : bft (q : ℂ) ≠ 0 := bft_ne_zero (by
    have := norm_le_four (k := (q : ℂ)) (Or.inr (by rw [Complex.norm_real, Real.norm_of_nonneg q_pos.le]))
    exact this)
  have b1 : ∀ k : ℂ, ‖k‖ = 1 → bft k = bft 1 := fun k hk => bft_radial (by rw [hk, norm_one])
  have bq : ∀ k : ℂ, ‖k‖ = q → bft k = bft q := fun k hk => bft_radial (by
    rw [hk, Complex.norm_real, Real.norm_of_nonneg q_pos.le])
  -- the symbols on `K`
  have s1 : ∀ k, k ∈ Kset → gsym α β k = if ‖k‖ = 1 then 1 else 0 := by
    intro k hk
    rcases hk with hk | hk
    · rw [if_pos hk, gsym, b1 k hk, hk, ← mul_assoc, ← mul_assoc, ← add_mul, h1, inv_mul_cancel₀ n1]
    · rw [if_neg (by rw [hk]; exact q_ne_one), gsym, bq k hk, hk, ← mul_assoc, ← mul_assoc, ← add_mul, h2, zero_mul]
  have s2 : ∀ k, k ∈ Kset → gsym α' β' k = if ‖k‖ = q then 1 else 0 := by
    intro k hk
    rcases hk with hk | hk
    · rw [if_neg (by rw [hk]; exact q_ne_one.symm), gsym, b1 k hk, hk, ← mul_assoc, ← mul_assoc, ← add_mul, h1', zero_mul]
    · rw [if_pos hk, gsym, bq k hk, hk, ← mul_assoc, ← mul_assoc, ← add_mul, h2', inv_mul_cancel₀ nq]
  have a1 : gsym α β =ᵐ[(R2 P).spec (incl P f)] fun k => if ‖k‖ = 1 then 1 else 0 := by
    filter_upwards [hK'] with k hk using s1 k hk
  have a2 : gsym α' β' =ᵐ[(R2 P).spec (incl P f)] fun k => if ‖k‖ = q then 1 else 0 := by
    filter_upwards [hK'] with k hk using s2 k hk
  have m1 := gsym_memLp α β f
  have m2 := gsym_memLp α' β' f
  refine ⟨fun i => if i then gfield α' β' f else gfield α β f, hr, ?_, fun i => ?_⟩
  · apply incl_injective
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [map_add, incl_gfield, incl_gfield, ← (R2 P).sp_add m2 m1]
    conv_lhs => rw [← (R2 P).sp_one (f := incl P f)]
    refine (R2 P).sp_congr (memLp_const 1) ?_
    filter_upwards [a1, a2, hK'] with k h3 h4 h5
    rw [h3, h4]
    rcases h5 with h5 | h5
    · rw [if_neg (by rw [h5]; exact q_ne_one.symm), if_pos h5, zero_add]
    · rw [if_pos h5, if_neg (by rw [h5]; exact q_ne_one), add_zero]
  · cases i
    · simp only [Bool.false_eq_true, if_false, rad]
      refine helm_of_symbol (gfield_smooth α β f) (m1.ae_eq a1)
        ((incl_gfield α β f).trans ((R2 P).sp_congr m1 a1)) fun k hk => if_neg hk
    · simp only [if_true, rad]
      refine helm_of_symbol (gfield_smooth α' β' f) (m2.ae_eq a2)
        ((incl_gfield α' β' f).trans ((R2 P).sp_congr m2 a2)) fun k hk => if_neg hk

end Dodecagonal
