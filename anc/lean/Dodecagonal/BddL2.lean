import Dodecagonal.Cont

/-! # The near-shell part and the rest of a bounded field: `L²` identities -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped SchwartzMap InnerProductSpace ENNReal

/-! ### The profile functions -/
lemma z1_z (k : ℂ) (h : z1 k ≠ 0) : |‖k‖ ^ 2 - 1| < 1 / 100000 := by
  by_contra h'; exact h (rbp_zero (not_lt.1 h'))
lemma zr_z (k : ℂ) (h : zr k ≠ 0) : |‖k‖ ^ 2 - rr| < 1 / 100000 := by
  by_contra h'; exact h (rbp_zero (not_lt.1 h'))
lemma z1_zr (k : ℂ) : z1 k = 0 ∨ zr k = 0 := by
  by_contra h
  push Not at h
  have h1 := abs_lt.1 (z1_z k h.1)
  have h2 := abs_lt.1 (zr_z k h.2)
  have := rr_bds
  linarith
lemma chi_nonneg (k : ℂ) : 0 ≤ chi k := add_nonneg (rbp_nonneg k) (rbp_nonneg k)
lemma chi_le (k : ℂ) : chi k ≤ 1 := by
  rcases z1_zr k with h | h
  · rw [chi, h, zero_add]; exact rbp_le k
  · rw [chi, h, add_zero]; exact rbp_le k
lemma chi_meas : Measurable chi := rbp_meas.add rbp_meas
lemma z1_le_chi (k : ℂ) : z1 k ≤ chi k := le_add_of_nonneg_right (rbp_nonneg k)
lemma zr_le_chi (k : ℂ) : zr k ≤ chi k := le_add_of_nonneg_left (rbp_nonneg k)
lemma W_a (k : ℂ) : z1 k ^ 2 * (‖k‖ ^ 2 - 1) ^ 2 ≤ chi k ^ 2 * Wsym k := by
  by_cases h : z1 k = 0
  · rw [h]; have := mul_nonneg (sq_nonneg (chi k)) (Wsym_nonneg k); linarith
  · have h1 := abs_lt.1 (z1_z k h)
    have h2 := rr_bds
    have h3 : z1 k ^ 2 ≤ chi k ^ 2 := pow_le_pow_left₀ (rbp_nonneg k) (z1_le_chi k) 2
    have h4 : (‖k‖ ^ 2 - 1) ^ 2 ≤ Wsym k := by
      rw [Wsym, Q_rr]
      have : 1 ≤ (rr - ‖k‖ ^ 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 - ‖k‖ ^ 2)]
    exact mul_le_mul h3 h4 (sq_nonneg _) (sq_nonneg _)
lemma W_b (k : ℂ) : zr k ^ 2 * (‖k‖ ^ 2 - rr) ^ 2 ≤ chi k ^ 2 * Wsym k := by
  by_cases h : zr k = 0
  · rw [h]; have := mul_nonneg (sq_nonneg (chi k)) (Wsym_nonneg k); linarith
  · have h1 := abs_lt.1 (zr_z k h)
    have h2 := rr_bds
    have h3 : zr k ^ 2 ≤ chi k ^ 2 := pow_le_pow_left₀ (rbp_nonneg k) (zr_le_chi k) 2
    have h4 : (‖k‖ ^ 2 - rr) ^ 2 ≤ Wsym k := by
      rw [Wsym, Q_rr]
      have : 1 ≤ (1 - ‖k‖ ^ 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (rr - ‖k‖ ^ 2)]
    exact mul_le_mul h3 h4 (sq_nonneg _) (sq_nonneg _)
lemma W_h (k : ℂ) : (1 - chi k) ^ 2 ≤ 200000 ^ 2 * ((1 - chi k) ^ 2 * Wsym k) := by
  have h2 := rr_bds
  by_cases h1 : |‖k‖ ^ 2 - 1| ≤ 1 / 200000
  · have e : chi k = 1 := le_antisymm (chi_le k) (by have := z1_le_chi k; rwa [show z1 k = 1 from rbp_one h1] at this)
    rw [e]; norm_num
  by_cases h3 : |‖k‖ ^ 2 - rr| ≤ 1 / 200000
  · have e : chi k = 1 := le_antisymm (chi_le k) (by have := zr_le_chi k; rwa [show zr k = 1 from rbp_one h3] at this)
    rw [e]; norm_num
  have h4 : 1 ≤ 200000 ^ 2 * Wsym k := by
    rw [Wsym, Q_rr]
    have a1 : (1 / 200000 : ℝ) ^ 2 ≤ (1 - ‖k‖ ^ 2) ^ 2 := by
      rw [← sq_abs (1 - ‖k‖ ^ 2), abs_sub_comm]; exact pow_le_pow_left₀ (by norm_num) (not_le.1 h1).le 2
    have a2 : (1 / 200000 : ℝ) ^ 2 ≤ (rr - ‖k‖ ^ 2) ^ 2 := by
      rw [← sq_abs (rr - ‖k‖ ^ 2), abs_sub_comm]; exact pow_le_pow_left₀ (by norm_num) (not_le.1 h3).le 2
    rcases le_total (‖k‖ ^ 2) (rr - 1) with h | h
    · have : 1 ≤ (rr - ‖k‖ ^ 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 - ‖k‖ ^ 2)]
    · have : 1 ≤ (1 - ‖k‖ ^ 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (rr - ‖k‖ ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (1 - chi k))]
lemma chi_split (k : ℂ) : chi k ^ 2 * Wsym k + (1 - chi k) ^ 2 * Wsym k ≤ Wsym k := by
  have h1 := chi_nonneg k
  have h2 := chi_le k
  have h3 := Wsym_nonneg k
  have h4 : chi k ^ 2 + (1 - chi k) ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h4 h3]
lemma chi_bmr : Bmr chi := ⟨chi_meas, 1, fun k => by rw [abs_of_nonneg (chi_nonneg k)]; exact chi_le k⟩
lemma chi_bmr' : Bmr fun k => 1 - chi k := ⟨measurable_const.sub chi_meas, 1, fun k => by
  rw [abs_of_nonneg (by linarith [chi_le k])]; linarith [chi_nonneg k]⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {φ : Ω → ℂ} {B : ℝ} {g : Lp ℂ 2 P}

lemma cl_ua (hB : Bm B φ) (hg : g =ᵐ[P] φ) : cl P (ua hB) = (R2 P).rs g z1 := cl_cut zet1 hB hg
lemma cl_ub (hB : Bm B φ) (hg : g =ᵐ[P] φ) : cl P (ub hB) = (R2 P).rs g zr := cl_cut zetr hB hg
lemma z1_bmr : Bmr z1 := ⟨rbp_meas, 1, fun k => by rw [z1, abs_of_nonneg (rbp_nonneg k)]; exact rbp_le k⟩
lemma zr_bmr : Bmr zr := ⟨rbp_meas, 1, fun k => by rw [zr, abs_of_nonneg (rbp_nonneg k)]; exact rbp_le k⟩
lemma cl_u (hB : Bm B φ) (hg : g =ᵐ[P] φ) : cl P (ua hB + ub hB) = (R2 P).rs g chi := by
  rw [map_add, cl_ua hB hg, cl_ub hB hg]; exact ((R2 P).rs_add z1_bmr zr_bmr g).symm
lemma cl_h (hB : Bm B φ) (hg : g =ᵐ[P] φ) : g - cl P (ua hB + ub hB) = (R2 P).rs g fun k => 1 - chi k := by
  rw [cl_u hB hg]
  conv_lhs => enter [1]; rw [← Rep.rs_one (R := R2 P) g]
  have := (R2 P).rs_add (f := g) (a := fun k => 1 - chi k) (b := chi) chi_bmr' chi_bmr
  simp only [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

lemma rs_nsq {a : ℂ → ℝ} (ha : Bmr a) (g : Lp ℂ 2 P) : ‖(R2 P).rs g a‖ ^ 2 = ∫ k, a k ^ 2 ∂((R2 P).spec g) := by
  rw [rs, (R2 P).norm_sp_sq (ha.bmu.memLp _)]; simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
lemma bmr_int {a : ℂ → ℝ} (ha : Bmr a) (μ : Measure ℂ) [IsFiniteMeasure μ] : Integrable a μ := by
  obtain ⟨h1, B, hB⟩ := ha
  exact Integrable.of_bound h1.aestronglyMeasurable B (Eventually.of_forall hB)
lemma bmr_sq {a : ℂ → ℝ} (ha : Bmr a) (μ : Measure ℂ) [IsFiniteMeasure μ] : Integrable (fun k => a k ^ 2) μ := by
  have := bmr_int (ha.mul ha) μ; simpa only [← sq] using this
lemma rs_norm_le {a : ℂ → ℝ} (ha : Bmr a) (h : ∀ k, |a k| ≤ 1) (g : Lp ℂ 2 P) : ‖(R2 P).rs g a‖ ≤ ‖g‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  conv_rhs => rw [← Rep.rs_one (R := R2 P) g, rs_nsq ⟨measurable_const, 1, fun _ => by simp⟩]
  rw [rs_nsq ha]
  refine integral_mono (bmr_sq ha _) (integrable_const _) fun k => ?_
  simp only
  rw [one_pow, ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h k)

lemma shell_op (ρ : ℝ) (a : smAlg Ω) : shellOp P ρ a = (fieldTr P).op (Polynomial.X - Polynomial.C ρ) a := by
  have e : (Polynomial.X - Polynomial.C ρ : Polynomial ℝ) = Polynomial.X + Polynomial.C (-ρ) := by rw [Polynomial.C_neg]; ring
  rw [e, DiffTr.op_add, DiffTr.op_X, DiffTr.op_C, shellOp]; push_cast; module

/-- the defect is controlled by the elastic energy -/
lemma dfc_le (hB : Bm B φ) (hg : g =ᵐ[P] φ) (hW : Integrable Wsym ((R2 P).spec g)) :
    dfc P (ua hB) (ub hB) ≤ 2 * √(∫ k, chi k ^ 2 * Wsym k ∂((R2 P).spec g)) := by
  have hi : Integrable (fun k => chi k ^ 2 * Wsym k) ((R2 P).spec g) := by
    refine hW.mono' ((chi_meas.pow_const 2).mul Wsym_continuous.measurable).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    have h3 := Wsym_nonneg k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h3)]
    exact mul_le_of_le_one_left h3 (pow_le_one₀ (chi_nonneg k) (chi_le k))
  have h1 : n2 P (shellOp P 1 (ua hB)) ≤ √(∫ k, chi k ^ 2 * Wsym k ∂((R2 P).spec g)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [n2_cl, shell_op]
    obtain ⟨h2, h3⟩ := nsq_op (P := P) (z1_bmr.bmu.memLp _) (cl_ua hB hg) (Polynomial.X - Polynomial.C 1)
    rw [h3]
    refine integral_mono h2 hi fun k => ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact W_a k
  have h2 : n2 P (shellOp P rr (ub hB)) ≤ √(∫ k, chi k ^ 2 * Wsym k ∂((R2 P).spec g)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [n2_cl, shell_op]
    obtain ⟨h2, h3⟩ := nsq_op (P := P) (zr_bmr.bmu.memLp _) (cl_ub hB hg) (Polynomial.X - Polynomial.C rr)
    rw [h3]
    refine integral_mono h2 hi fun k => ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact W_b k
  rw [dfc]; linarith

lemma dfc_smul (s : ℝ) (a b : smAlg Ω) : dfc P ((s : ℂ) • a) ((s : ℂ) • b) = |s| * dfc P a b := by
  have h : ∀ (ρ : ℝ) (a : smAlg Ω), n2 P (shellOp P ρ ((s : ℂ) • a)) = |s| * n2 P (shellOp P ρ a) := by
    intro ρ a
    rw [n2_cl, n2_cl, shell_op, shell_op, map_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [dfc, h, h, dfc]; ring
lemma n2_smul (s : ℝ) (a : smAlg Ω) : n2 P ((s : ℂ) • a) = |s| * n2 P a := by
  rw [n2_cl, n2_cl, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
lemma near2_smul {a b : smAlg Ω} (n : Near2 a b) (s : ℝ) : Near2 ((s : ℂ) • a) ((s : ℂ) • b) where
  ra := by rw [cj_smul, conj_ofReal, n.ra]
  rb := by rw [cj_smul, conj_ofReal, n.rb]
  pa := n.pa.smul _
  pb := n.pb.smul _

/-! ### Real parts -/
noncomputable def reS (u : smAlg Ω) (ω : Ω) : ℝ := (u.1 ω).re
lemma reS_eq {u : smAlg Ω} (h : cj u = u) (ω : Ω) : u.1 ω = (reS u ω : ℂ) := by
  have h1 : (starRingEnd ℂ) (u.1 ω) = u.1 ω := congrFun (congrArg Subtype.val h) ω
  exact (Complex.conj_eq_iff_re.1 h1).symm
lemma reS_meas (u : smAlg Ω) : Measurable (reS u) := Complex.measurable_re.comp u.2.meas
lemma reS_le (u : smAlg Ω) (ω : Ω) : |reS u ω| ≤ ‖u.1 ω‖ := Complex.abs_re_le_norm _
lemma bint {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

lemma Pt_real {u : smAlg Ω} (h : cj u = u) (t : ℝ) : Pt P t u = t * ∫ ω, reS u ω ^ 4 ∂P - ∫ ω, reS u ω ^ 3 ∂P + (12 - 282 * t) * ∫ ω, reS u ω ^ 2 ∂P + (3384 * t - 96) := by
  have e4 : (fieldTr P).tr (u * u * u * u) = ((∫ ω, reS u ω ^ 4 ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change u.1 ω * u.1 ω * u.1 ω * u.1 ω = _
    rw [reS_eq h]; push_cast; ring
  have e3 : (fieldTr P).tr (u * u * u) = ((∫ ω, reS u ω ^ 3 ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change u.1 ω * u.1 ω * u.1 ω = _
    rw [reS_eq h]; push_cast; ring
  have e2 : (fieldTr P).tr (u * u) = ((∫ ω, reS u ω ^ 2 ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change u.1 ω * u.1 ω = _
    rw [reS_eq h]; push_cast; ring
  rw [Pt, e4, e3, e2, ofReal_re, ofReal_re, ofReal_re]

/-- `t³ P_t(u/t) = 𝔼 (r u² - u³ + u⁴) - e(r)` -/
lemma Pt_scale {u : smAlg Ω} (h : cj u = u) {t : ℝ} (ht : 0 < t) : t ^ 3 * Pt P t (((t⁻¹ : ℝ) : ℂ) • u)
    = rOf t * ∫ ω, reS u ω ^ 2 ∂P - ∫ ω, reS u ω ^ 3 ∂P + ∫ ω, reS u ω ^ 4 ∂P - eOf t := by
  have h' : cj (((t⁻¹ : ℝ) : ℂ) • u) = ((t⁻¹ : ℝ) : ℂ) • u := by rw [cj_smul, conj_ofReal, h]
  have e : ∀ ω, reS (((t⁻¹ : ℝ) : ℂ) • u) ω = t⁻¹ * reS u ω := fun ω => by
    change (((t⁻¹ : ℝ) : ℂ) * u.1 ω).re = _; rw [re_ofReal_mul]; rfl
  rw [Pt_real h']
  simp only [e, mul_pow, integral_const_mul]
  rw [rOf, eOf]
  field_simp
  ring
end
end Dodecagonal
