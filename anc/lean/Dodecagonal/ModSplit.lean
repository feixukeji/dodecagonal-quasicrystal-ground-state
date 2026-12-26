import Dodecagonal.ModTerms

/-! # The energy of a field close to one star: `u`, the remainder `h`, and the second order terms -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Rep OneStar Set
open scoped SchwartzMap InnerProductSpace ENNReal

namespace Dat
variable {M t₁ : ℝ}

/-! ### The profile of the near part -/

lemma ctr_far {i j : Fin 24} (h : i ≠ j) {k : ℂ} (hk : ‖k - Dc i‖ ≤ 1 / 100) : ctr j k = 0 := by
  refine bpr_zero ?_
  have h1 : 1 / 6 ≤ ‖Dc i - Dc j‖ := by
    have := sep_diff (m := 1) (n := 1) (by norm_num) (by norm_num) (fun _ => i) (fun _ => j) (by simpa using fun h' => h (Dvec_injective h'))
    simp only [Fin.sum_univ_one] at this
    exact this
  have h2 : ‖Dc i - Dc j‖ ≤ ‖k - Dc j‖ + ‖k - Dc i‖ := by
    have := norm_sub_le (k - Dc j) (k - Dc i)
    rwa [show k - Dc j - (k - Dc i) = Dc i - Dc j by ring] at this
  norm_num at h1 h2 hk ⊢; linarith
lemma ctS_near {i : Fin 24} {k : ℂ} (hk : ‖k - Dc i‖ ≤ 1 / 100) : ctS k = 1 := by
  rw [ctS, Finset.sum_eq_single i (fun j _ hj => ctr_far (Ne.symm hj) hk) fun h => absurd (Finset.mem_univ i) h]
  exact bpr_one hk
lemma ctS_far {k : ℂ} (hk : k ∈ QQ) : ctS k = 0 := by
  refine Finset.sum_eq_zero fun j _ => bpr_zero ?_
  have h1 : |‖k‖ - ‖Dc j‖| ≤ ‖k - Dc j‖ := abs_norm_sub_norm_le _ _
  rcases (Dc_mem_K j : ‖Dc j‖ = 1 ∨ ‖Dc j‖ = q) with h | h <;> rw [h] at h1
  · have := hk.1; norm_num at this ⊢; linarith
  · have := hk.2; norm_num at this ⊢; linarith
lemma ctS_bmr : Bmr ctS := ⟨ctS_meas, 24, fun k => by rw [abs_of_nonneg (ctS_nonneg k)]; exact ctS_le k⟩
lemma ctS_bmr' : Bmr fun k => 1 - ctS k := ⟨measurable_const.sub ctS_meas, 24, fun k => abs_le.2 ⟨by linarith [ctS_le k], by linarith [ctS_nonneg k]⟩⟩
lemma ctS_cases {k : ℂ} (hk : k ∈ WS) : ctS k = 1 ∨ (ctS k = 0 ∧ k ∈ QQ) := by
  rcases hk with ⟨i, h⟩ | h
  · exact Or.inl (ctS_near h)
  · exact Or.inr ⟨ctS_far h, h⟩

/-! ### The remainder -/

lemma wd_meas : Measurable fun k => ENNReal.ofReal ((1 - ctS k) ^ 2) := ((measurable_const.sub ctS_meas).pow_const 2).ennreal_ofReal

lemma cl_us (D : Dat.{u} M t₁) : cl D.sys.P D.us = (R2 D.sys.P).rs D.gc ctS := by
  have h1 : ∀ T : Finset (Fin 24), (R2 D.sys.P).rs D.gc (fun k => ∑ j ∈ T, ctr j k) = ∑ j ∈ T, (R2 D.sys.P).rs D.gc (ctr j) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := (R2 D.sys.P).sp_smul (f := D.gc) (m := fun _ => 1) (memLp_const 1) 0
      rw [zero_smul] at this
      simpa [rs] using this
    | insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      rw [← ih]
      refine (R2 D.sys.P).rs_add bpr_bmr ⟨Finset.measurable_fun_sum _ fun _ _ => bpr_meas, 24, fun k => ?_⟩ D.gc
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => bpr_nonneg)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ => bpr_nonneg).trans (ctS_le k)
  rw [us, map_smul, map_sum]
  simp only [cl_V]
  rw [← Finset.smul_sum, smul_smul, ← ofReal_mul, mul_inv_cancel₀ D.t_pos'.ne', ofReal_one, one_smul, ← h1]; rfl

/-- the remainder `h = φ - u` -/
noncomputable def hr (D : Dat.{u} M t₁) (ω : D.sys.Ω) : ℝ := D.φ ω - D.ur ω
noncomputable def hc (D : Dat.{u} M t₁) : Lp ℂ 2 D.sys.P := D.gc - cl D.sys.P D.us
lemma hc_eq (D : Dat.{u} M t₁) : D.hc = (R2 D.sys.P).rs D.gc fun k => 1 - ctS k := by
  rw [hc, cl_us]
  conv_lhs => enter [1]; rw [← Rep.rs_one (R := R2 D.sys.P) D.gc]
  have := (R2 D.sys.P).rs_add (f := D.gc) (a := fun k => 1 - ctS k) (b := ctS) ctS_bmr' ctS_bmr
  simp only [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]
lemma gc_sp (D : Dat.{u} M t₁) : (R2 D.sys.P).spec D.gc = spm D.sys.P D.φ := Dodecagonal.gc_spec D.meas D.bd
lemma hc_spec (D : Dat.{u} M t₁) : (R2 D.sys.P).spec D.hc = (spm D.sys.P D.φ).withDensity fun k => ENNReal.ofReal ((1 - ctS k) ^ 2) := by
  rw [hc_eq, rs, (R2 D.sys.P).spec_sp (ctS_bmr'.bmu.memLp _), gc_sp]
  congr 1; funext k
  rw [norm_real, Real.norm_eq_abs, sq_abs]
lemma hc_con (D : Dat.{u} M t₁) : (R2 D.sys.P).Con D.hc QQ := by
  rw [Rep.Con, hc_spec, ae_withDensity_iff wd_meas]
  filter_upwards [D.spec] with k hk h
  rcases ctS_cases hk with h1 | h1
  · rw [h1] at h; simp at h
  · exact h1.2
lemma hc_int (D : Dat.{u} M t₁) (f : ℂ → ℝ) : ∫ k, f k ∂((R2 D.sys.P).spec D.hc) = ∫ k, (1 - ctS k) ^ 2 * f k ∂(spm D.sys.P D.φ) := by
  rw [hc_spec, integral_withDensity_eq_integral_toReal_smul wd_meas (Eventually.of_forall fun k => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
lemma W_i (D : Dat.{u} M t₁) (el : elast D.sys.P D.φ ≠ ∞) : Integrable Wsym (spm D.sys.P D.φ) := (W_int el).1
lemma hc_W (D : Dat.{u} M t₁) (el : elast D.sys.P D.φ ≠ ∞) : Integrable Wsym ((R2 D.sys.P).spec D.hc) := by
  rw [hc_spec, integrable_withDensity_iff_integrable_smul' wd_meas (Eventually.of_forall fun k => ENNReal.ofReal_lt_top)]
  refine ((D.W_i el).const_mul (24 ^ 2)).mono' ((wd_meas.ennreal_toReal.smul Wsym_continuous.measurable).aestronglyMeasurable) (Eventually.of_forall fun k => ?_)
  have h1 := Wsym_nonneg k
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h1)]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [ctS_le k]) (by linarith [ctS_nonneg k])) h1

/-- the elastic energy splits -/
lemma elast_eq (D : Dat.{u} M t₁) (el : elast D.sys.P D.φ ≠ ∞) : (elast D.sys.P D.φ).toReal = D.EL + ∫ k, Wsym k ∂((R2 D.sys.P).spec D.hc) := by
  have h2 : Integrable (fun k => (1 - ctS k) ^ 2 * Wsym k) (spm D.sys.P D.φ) := by
    refine ((D.W_i el).const_mul (24 ^ 2)).mono' (((measurable_const.sub ctS_meas).pow_const 2).mul Wsym_continuous.measurable).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    have h1 := Wsym_nonneg k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h1)]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [ctS_le k]) (by linarith [ctS_nonneg k])) h1
  rw [(W_int el).2, hc_int, EL, ← integral_add (bmr_int ctW_bmr _) h2]
  refine integral_congr_ae ?_
  filter_upwards [D.spec] with k hk
  rcases ctS_cases hk with h1 | h1
  · rw [h1]; ring
  · rw [h1.1]; ring

lemma ur_meas (D : Dat.{u} M t₁) : Measurable D.ur := reS_meas _
lemma ur_bd (D : Dat.{u} M t₁) : ∃ B, ∀ ω, |D.ur ω| ≤ B := by
  obtain ⟨B, hB⟩ := smAlg.bm D.us
  exact ⟨B, fun ω => (reS_le _ _).trans (hB.2 ω)⟩
lemma hr_meas (D : Dat.{u} M t₁) : Measurable D.hr := D.meas.sub D.ur_meas
lemma hr_bd (D : Dat.{u} M t₁) : ∃ B, ∀ ω, |D.hr ω| ≤ B := by
  obtain ⟨B, hB⟩ := D.ur_bd
  exact ⟨M + B, fun ω => (abs_sub _ _).trans (add_le_add (D.bd ω) (hB ω))⟩
lemma hc_ae (D : Dat.{u} M t₁) : D.hc =ᵐ[D.sys.P] fun ω => (D.hr ω : ℂ) := by
  filter_upwards [Lp.coeFn_sub D.gc (cl D.sys.P D.us), gc_ae (P := D.sys.P) D.meas D.bd, cl_coe (P := D.sys.P) D.us] with ω e1 e2 e3
  rw [hc, e1, Pi.sub_apply, e3, ur_eq, hr, ofReal_sub]; exact congrArg₂ (· - ·) e2 rfl
lemma h_sq (D : Dat.{u} M t₁) : ∫ ω, D.hr ω ^ 2 ∂D.sys.P = ((R2 D.sys.P).spec D.hc).real univ := by
  have h1 : ‖D.hc‖ ^ 2 = ∫ ω, D.hr ω ^ 2 ∂D.sys.P := by
    rw [l2_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [D.hc_ae] with ω h
    rw [h, norm_real, Real.norm_eq_abs, sq_abs]
  have h2 := (R2 D.sys.P).norm_sp_sq (f := D.hc) (m := fun _ => 1) (memLp_const 1)
  rw [(R2 D.sys.P).sp_one] at h2
  rw [← h1, h2]; simp
lemma inner_h (D : Dat.{u} M t₁) (f : smAlg D.sys.Ω) (g : D.sys.Ω → ℝ) (hf : ∀ ω, f.1 ω = (g ω : ℂ)) : ∫ ω, g ω * D.hr ω ∂D.sys.P = (⟪cl D.sys.P f, D.hc⟫_ℂ).re := by
  have h : ⟪cl D.sys.P f, D.hc⟫_ℂ = ((∫ ω, g ω * D.hr ω ∂D.sys.P : ℝ) : ℂ) := by
    rw [inner2, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [cl_coe (P := D.sys.P) f, D.hc_ae] with ω h1 h2
    rw [h1, h2, hf, conj_ofReal, ofReal_mul]
  rw [h, ofReal_re]
lemma uh_zero (D : Dat.{u} M t₁) : ∫ ω, D.ur ω * D.hr ω ∂D.sys.P = 0 := by
  rw [D.inner_h D.us D.ur D.ur_eq, cl_us, hc_eq, (R2 D.sys.P).rs_inner ctS_bmr ctS_bmr']
  have h1 : (R2 D.sys.P).rs D.gc (fun k => ctS k * (1 - ctS k)) = (R2 D.sys.P).rs D.gc fun _ => 0 := by
    have h2 : (R2 D.sys.P).Con D.gc WS := by rw [Rep.Con, gc_sp]; exact D.spec
    refine h2.rs_congr (Bmu.memLp (Bmr.bmu ⟨ctS_meas.mul (measurable_const.sub ctS_meas), 24 * 24, fun k => ?_⟩) _) fun k hk => ?_
    · change |ctS k * (1 - ctS k)| ≤ _
      rw [abs_mul]
      exact mul_le_mul (by rw [abs_of_nonneg (ctS_nonneg k)]; exact ctS_le k) (abs_le.2 ⟨by linarith [ctS_le k], by linarith [ctS_nonneg k]⟩) (abs_nonneg _) (by norm_num)
    · rcases ctS_cases hk with h | h
      · rw [h]; ring
      · rw [h.1]; ring
  have h3 : (R2 D.sys.P).rs D.gc (fun _ => 0) = 0 := by
    have := (R2 D.sys.P).sp_smul (f := D.gc) (m := fun _ => 1) (memLp_const 1) 0
    rw [zero_smul] at this
    simpa [rs] using this
  rw [h1, h3, inner_zero_right, zero_re]

lemma r_nonneg (D : Dat.{u} M t₁) : 0 ≤ rOf D.t := by
  have h1 := D.t_pos'
  have h2 := D.ht'
  rw [rOf]; nlinarith

/-- the potential energy in terms of `u` and `h` -/
theorem pot_split (D : Dat.{u} M t₁) : (rOf D.t * ∫ ω, D.ur ω ^ 2 ∂D.sys.P - ∫ ω, D.ur ω ^ 3 ∂D.sys.P + ∫ ω, D.ur ω ^ 4 ∂D.sys.P)
      + ∫ ω, (4 * D.ur ω ^ 3 - 3 * D.ur ω ^ 2) * D.hr ω ∂D.sys.P - 3 / 8 * ∫ ω, D.hr ω ^ 2 ∂D.sys.P ≤ energyF D.sys.P (rOf D.t) D.φ := by
  rw [energyF_eq (bmem D.meas D.bd)]
  obtain ⟨Bu, bu⟩ := D.ur_bd
  obtain ⟨Bh, bh⟩ := D.hr_bd
  have mu := D.ur_meas
  have mh := D.hr_meas
  have i2 := pint (P := D.sys.P) mu bu 2
  have i3 := pint (P := D.sys.P) mu bu 3
  have i4 := pint (P := D.sys.P) mu bu 4
  have j2 := pint (P := D.sys.P) mh bh 2
  have ig : Integrable (fun ω => (4 * D.ur ω ^ 3 - 3 * D.ur ω ^ 2) * D.hr ω) D.sys.P :=
    ((i3.const_mul 4).sub (i2.const_mul 3)).mul_bdd (c := Bh) mh.aestronglyMeasurable (Eventually.of_forall bh)
  have iuh : Integrable (fun ω => D.ur ω * D.hr ω) D.sys.P := (bint mu bu).mul_bdd (c := Bh) mh.aestronglyMeasurable (Eventually.of_forall bh)
  have p3 := pint (P := D.sys.P) D.meas D.bd 3
  have p4 := pint (P := D.sys.P) D.meas D.bd 4
  have e : ∀ ω, D.φ ω = D.ur ω + D.hr ω := fun ω => by rw [hr]; ring
  have a1 : (∫ ω, D.ur ω ^ 4 ∂D.sys.P - ∫ ω, D.ur ω ^ 3 ∂D.sys.P + ∫ ω, (4 * D.ur ω ^ 3 - 3 * D.ur ω ^ 2) * D.hr ω ∂D.sys.P - 3 / 8 * ∫ ω, D.hr ω ^ 2 ∂D.sys.P)
      ≤ ∫ ω, D.φ ω ^ 4 ∂D.sys.P - ∫ ω, D.φ ω ^ 3 ∂D.sys.P := by
    have k1 : Integrable (fun ω => D.ur ω ^ 4 - D.ur ω ^ 3) D.sys.P := i4.sub i3
    have k2 : Integrable (fun ω => D.ur ω ^ 4 - D.ur ω ^ 3 + (4 * D.ur ω ^ 3 - 3 * D.ur ω ^ 2) * D.hr ω) D.sys.P := k1.add ig
    rw [← integral_const_mul, ← integral_sub i4 i3, ← integral_add k1 ig, ← integral_sub k2 (j2.const_mul _), ← integral_sub p4 p3]
    refine integral_mono (k2.sub (j2.const_mul _)) (p4.sub p3) fun ω => ?_
    have := bdd_pot_split (D.ur ω) (D.hr ω)
    simp only [e ω]; exact this
  have a2 : ∫ ω, D.φ ω ^ 2 ∂D.sys.P = ∫ ω, D.ur ω ^ 2 ∂D.sys.P + 2 * ∫ ω, D.ur ω * D.hr ω ∂D.sys.P + ∫ ω, D.hr ω ^ 2 ∂D.sys.P := by
    have k1 : Integrable (fun ω => D.ur ω ^ 2 + 2 * (D.ur ω * D.hr ω)) D.sys.P := i2.add (iuh.const_mul 2)
    rw [← integral_const_mul, ← integral_add i2 (iuh.const_mul 2), ← integral_add k1 j2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [e ω]; ring
  have a4 : 0 ≤ ∫ ω, D.hr ω ^ 2 ∂D.sys.P := integral_nonneg fun ω => sq_nonneg _
  rw [D.uh_zero, mul_zero, add_zero] at a2
  have a5 := mul_nonneg D.r_nonneg a4
  rw [a2, mul_add]; linarith

/-- the energy is bounded below by that of `u`, the elastic energy of `u`, and a second order term -/
theorem total_split (D : Dat.{u} M t₁) (el : elast D.sys.P D.φ ≠ ∞) {C : ℝ} (hC : 10 ^ 7 ≤ C) :
    eOf D.t + c0 t₁ * D.ED + C * D.EL - 1 / 4 * ∑ s ∈ TF, ∫ k, iA C k ∂((R2 D.sys.P).spec (cl D.sys.P (D.Gs s))) ≤ C * (elast D.sys.P D.φ).toReal + energyF D.sys.P (rOf D.t) D.φ := by
  have h1 := D.pot_split
  have h2 := D.energy_ge
  have h3 := D.elast_eq el
  have h4 := square (R := R2 D.sys.P) TF (fun s => cl D.sys.P (D.Gs s)) (fun s => {k | ‖k - toC s‖ < 34 / 1000}) (fun s _ => measurableSet_lt (by fun_prop) measurable_const)
    (fun s hs k hk => by
      rw [mem_closedBall_zero_iff]
      have a1 := TF_le hs
      have a2 : ‖k‖ ≤ ‖k - toC s‖ + ‖toC s‖ := by have := norm_add_le (k - toC s) (toC s); rwa [sub_add_cancel] at this
      have a3 : ‖k - toC s‖ < 34 / 1000 := hk
      linarith)
    (fun s hs s' hs' hne => by
      rw [Set.disjoint_left]
      intro k h1 h2
      have a1 : ‖k - toC s‖ < 34 / 1000 := h1
      have a2 : ‖k - toC s'‖ < 34 / 1000 := h2
      have a3 := TF_sep hs hs' hne
      have a4 : ‖toC s - toC s'‖ ≤ ‖k - toC s'‖ + ‖k - toC s‖ := by
        have := norm_sub_le (k - toC s') (k - toC s)
        rwa [show k - toC s' - (k - toC s) = toC s - toC s' by ring] at this
      linarith) (fun s _ => D.Gs_con s) D.hc_con (D.hc_W el) hC
  rw [← map_sum, ← D.inner_h _ _ D.sum_Gs, integral_sub ((D.hc_W el).const_mul C) (integrable_const _), integral_const_mul, integral_const, smul_eq_mul, ← D.h_sq] at h4
  rw [h3]
  linarith
end Dat
end Dodecagonal
