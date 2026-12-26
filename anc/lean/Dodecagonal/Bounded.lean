import Dodecagonal.BddL2

/-! # Bounded fields with a finite penalty (Theorem 9.4) -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped SchwartzMap InnerProductSpace ENNReal

/-- the scalar absorption argument -/
lemma absorb {K1 K2 w : ℝ} (hw : 0 ≤ w) {C X Y N H : ℝ} (hC : 0 < C) (hC' : 3 / 2 * w ≤ C) (hY : 0 ≤ Y)
    (hH0 : 0 ≤ H) (hH : H ^ 2 ≤ w * Y ^ 2) (hK2 : 0 ≤ K2) (hN : 0 ≤ N) :
    C / 2 * (X ^ 2 + Y ^ 2) - (K1 ^ 2 / 2 + K2 ^ 2 * w) / C * N ^ 2 ≤ C * (X ^ 2 + Y ^ 2) - K1 * X * N - K2 * N * H - 3 / 8 * H ^ 2 := by
  have h1 : K1 * X * N ≤ C / 2 * X ^ 2 + K1 ^ 2 / 2 / C * N ^ 2 := by
    have h := sq_nonneg (C * X - K1 * N)
    have e : C / 2 * X ^ 2 + K1 ^ 2 / 2 / C * N ^ 2 - K1 * X * N = (C * X - K1 * N) ^ 2 / (2 * C) := by field_simp; ring
    have : 0 ≤ (C * X - K1 * N) ^ 2 / (2 * C) := by positivity
    linarith
  have h2 : 3 / 8 * H ^ 2 ≤ C / 4 * Y ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hC' (sq_nonneg Y)]
  have hs := Real.sq_sqrt hw
  have h3 : H ≤ √w * Y := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, hs]; exact hH
  have h4 : K2 * N * H ≤ C / 4 * Y ^ 2 + K2 ^ 2 * w / C * N ^ 2 := by
    have h5 : K2 * N * H ≤ K2 * N * (√w * Y) := mul_le_mul_of_nonneg_left h3 (mul_nonneg hK2 hN)
    have e : C / 4 * Y ^ 2 + K2 ^ 2 * w / C * N ^ 2 - K2 * N * (√w * Y) = (C * Y - 2 * K2 * √w * N) ^ 2 / (4 * C) := by
      field_simp; ring_nf; rw [hs]; ring
    have : 0 ≤ (C * Y - 2 * K2 * √w * N) ^ 2 / (4 * C) := by positivity
    linarith
  have e : (K1 ^ 2 / 2 + K2 ^ 2 * w) / C * N ^ 2 = K1 ^ 2 / 2 / C * N ^ 2 + K2 ^ 2 * w / C * N ^ 2 := by ring
  rw [e]; linarith

lemma bdd_pot_split (u h : ℝ) : u ^ 4 - u ^ 3 + (4 * u ^ 3 - 3 * u ^ 2) * h - 3 / 8 * h ^ 2 ≤ (u + h) ^ 4 - (u + h) ^ 3 := by
  have e : (u + h) ^ 4 - (u + h) ^ 3 - (u ^ 4 - u ^ 3 + (4 * u ^ 3 - 3 * u ^ 2) * h - 3 / 8 * h ^ 2) = h ^ 2 * ((h + (4 * u - 1) / 2) ^ 2 + 2 * (u - 1 / 4) ^ 2) := by ring
  have : 0 ≤ h ^ 2 * ((h + (4 * u - 1) / 2) ^ 2 + 2 * (u - 1 / 4) ^ 2) := by positivity
  linarith

section
variable {Ω : Type u} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {φ : Ω → ℝ} {M : ℝ}

lemma bmc (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) : Bm M fun ω => (φ ω : ℂ) :=
  ⟨Complex.measurable_ofReal.comp h1, fun ω => by rw [Complex.norm_real]; exact h2 ω⟩
lemma bmem (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) : MemLp φ 4 P := MemLp.of_bound h1.aestronglyMeasurable M (Eventually.of_forall h2)

/-- the near-shell components `u₁, u_q` of a bounded field, `u = u₁ + u_q = χ(D) φ` -/
noncomputable def uA (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) : smAlg Ω := ua (bmc h1 h2)
noncomputable def uB (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) : smAlg Ω := ub (bmc h1 h2)
/-- the near-shell part `u` as a real field -/
noncomputable def uR (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) : Ω → ℝ := reS (uA h1 h2 + uB h1 h2)
/-- the remainder `h = φ - u` -/
noncomputable def hR (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) (ω : Ω) : ℝ := φ ω - uR h1 h2 ω

omit [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] in
lemma M_nonneg {φ : Ω → ℝ} {M : ℝ} (h2 : ∀ ω, |φ ω| ≤ M) (ω : Ω) : 0 ≤ M := (abs_nonneg _).trans (h2 ω)

variable (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M)

lemma nearAB : Near2 (uA h1 h2) (uB h1 h2) := near2 _ fun ω => conj_ofReal _
lemma cju : cj (uA h1 h2 + uB h1 h2) = uA h1 h2 + uB h1 h2 := by rw [cj_add, (nearAB h1 h2).ra, (nearAB h1 h2).rb]
lemma uR_eq (ω : Ω) : (uA h1 h2 + uB h1 h2 : smAlg Ω).1 ω = (uR h1 h2 ω : ℂ) := reS_eq (cju h1 h2) ω
lemma uR_meas : Measurable (uR h1 h2) := reS_meas _
lemma hR_meas : Measurable (hR h1 h2) := h1.sub (uR_meas h1 h2)
lemma uR_le (ω : Ω) : |uR h1 h2 ω| ≤ 2 * (M * Kc) := by
  have k1 : ‖(uA h1 h2).1 ω‖ ≤ M * Kc := ua_le (bmc h1 h2) (M_nonneg h2 ω) ω
  have k2 : ‖(uB h1 h2).1 ω‖ ≤ M * Kc := ub_le (bmc h1 h2) (M_nonneg h2 ω) ω
  have k3 : |uR h1 h2 ω| ≤ ‖(uA h1 h2).1 ω + (uB h1 h2).1 ω‖ := reS_le (uA h1 h2 + uB h1 h2) ω
  have k4 := norm_add_le ((uA h1 h2).1 ω) ((uB h1 h2).1 ω)
  linarith
lemma hR_le (ω : Ω) : |hR h1 h2 ω| ≤ M + 2 * (M * Kc) := (abs_sub _ _).trans (add_le_add (h2 ω) (uR_le h1 h2 ω))

variable (P) in
/-- the class of the field -/
noncomputable def gc (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) : Lp ℂ 2 P := incl P (toL4 (bmem (P := P) h1 h2))
lemma gc_ae : gc P h1 h2 =ᵐ[P] fun ω => (φ ω : ℂ) := (incl_coe _).trans (toL4_coe _)
lemma gc_spec : (R2 P).spec (gc P h1 h2) = spm P φ := (spm_eq (bmem h1 h2)).symm
lemma gc_nsq : ‖gc P h1 h2‖ ^ 2 = ∫ ω, φ ω ^ 2 ∂P := m2_eq _

lemma u2 : ∫ ω, uR h1 h2 ω ^ 2 ∂P = ‖cl P (uA h1 h2 + uB h1 h2)‖ ^ 2 := by
  rw [l2_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [cl_coe (P := P) (uA h1 h2 + uB h1 h2)] with ω h
  rw [h, uR_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
lemma h_ae : (gc P h1 h2 - cl P (uA h1 h2 + uB h1 h2) : Lp ℂ 2 P) =ᵐ[P] fun ω => (hR h1 h2 ω : ℂ) := by
  filter_upwards [Lp.coeFn_sub (gc P h1 h2) (cl P (uA h1 h2 + uB h1 h2)), gc_ae (P := P) h1 h2, cl_coe (P := P) (uA h1 h2 + uB h1 h2)] with ω e1 e2 e3
  rw [e1, Pi.sub_apply, e2, e3, uR_eq, hR, ofReal_sub]
lemma h2' : ∫ ω, hR h1 h2 ω ^ 2 ∂P = ‖gc P h1 h2 - cl P (uA h1 h2 + uB h1 h2)‖ ^ 2 := by
  rw [l2_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [h_ae (P := P) h1 h2] with ω h
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
lemma uh_nonneg : 0 ≤ ∫ ω, uR h1 h2 ω * hR h1 h2 ω ∂P := by
  have e : ((∫ ω, uR h1 h2 ω * hR h1 h2 ω ∂P : ℝ) : ℂ) = ⟪cl P (uA h1 h2 + uB h1 h2), gc P h1 h2 - cl P (uA h1 h2 + uB h1 h2)⟫_ℂ := by
    rw [inner2, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [cl_coe (P := P) (uA h1 h2 + uB h1 h2), h_ae (P := P) h1 h2] with ω e1 e2
    rw [e1, e2, uR_eq, conj_ofReal, ofReal_mul]
  have e2 : ⟪cl P (uA h1 h2 + uB h1 h2), gc P h1 h2 - cl P (uA h1 h2 + uB h1 h2)⟫_ℂ = ((∫ k, chi k * (1 - chi k) ∂((R2 P).spec (gc P h1 h2)) : ℝ) : ℂ) := by
    rw [uA, uB, cl_h (bmc h1 h2) (gc_ae h1 h2), cl_u (bmc h1 h2) (gc_ae h1 h2), rs, rs, (R2 P).inner_sp (chi_bmr.bmu.memLp _) (chi_bmr'.bmu.memLp _), ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [conj_ofReal, ofReal_mul]
  rw [e2, ofReal_inj] at e
  rw [e]
  exact integral_nonneg fun k => mul_nonneg (chi_nonneg k) (by linarith [chi_le k])

variable (P) in
/-- the elastic energies of `u` and `h` as integrals -/
noncomputable def EU (φ : Ω → ℝ) : ℝ := ∫ k, chi k ^ 2 * Wsym k ∂(spm P φ)
variable (P) in
noncomputable def EH (φ : Ω → ℝ) : ℝ := ∫ k, (1 - chi k) ^ 2 * Wsym k ∂(spm P φ)
lemma EU_nonneg (φ : Ω → ℝ) : 0 ≤ EU P φ := integral_nonneg fun k => mul_nonneg (sq_nonneg _) (Wsym_nonneg k)
lemma EH_nonneg (φ : Ω → ℝ) : 0 ≤ EH P φ := integral_nonneg fun k => mul_nonneg (sq_nonneg _) (Wsym_nonneg k)

lemma W_int {φ : Ω → ℝ} (hE : elast P φ ≠ ∞) : Integrable Wsym (spm P φ) ∧ (elast P φ).toReal = ∫ k, Wsym k ∂(spm P φ) := by
  have h : Integrable Wsym (spm P φ) := by
    refine ⟨Wsym_continuous.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall Wsym_nonneg)]
    exact lt_top_iff_ne_top.2 hE
  exact ⟨h, (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall Wsym_nonneg) h.1).symm⟩
lemma mulW_int {φ : Ω → ℝ} (hE : elast P φ ≠ ∞) {a : ℂ → ℝ} (ha : Measurable a) (h0 : ∀ k, |a k| ≤ 1) : Integrable (fun k => a k ^ 2 * Wsym k) (spm P φ) := by
  refine (W_int hE).1.mono' ((ha.pow_const 2).mul Wsym_continuous.measurable).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  have h3 := Wsym_nonneg k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h3)]
  refine mul_le_of_le_one_left h3 ?_
  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h0 k)
lemma chi_abs (k : ℂ) : |chi k| ≤ 1 := by rw [abs_of_nonneg (chi_nonneg k)]; exact chi_le k
lemma chi_abs' (k : ℂ) : |1 - chi k| ≤ 1 := by rw [abs_of_nonneg (by linarith [chi_le k])]; linarith [chi_nonneg k]
lemma split_le {φ : Ω → ℝ} (hE : elast P φ ≠ ∞) : EU P φ + EH P φ ≤ (elast P φ).toReal := by
  rw [(W_int hE).2, EU, EH, ← integral_add (mulW_int hE chi_meas chi_abs) (mulW_int hE chi_bmr'.1 chi_abs')]
  exact integral_mono ((mulW_int hE chi_meas chi_abs).add (mulW_int hE chi_bmr'.1 chi_abs')) (W_int hE).1 chi_split
lemma h2_le (hE : elast P φ ≠ ∞) : ∫ ω, hR h1 h2 ω ^ 2 ∂P ≤ 200000 ^ 2 * EH P φ := by
  rw [h2', uA, uB, cl_h (bmc h1 h2) (gc_ae h1 h2), rs_nsq chi_bmr', gc_spec, EH, ← integral_const_mul]
  exact integral_mono (bmr_sq chi_bmr' _) ((mulW_int hE chi_bmr'.1 chi_abs').const_mul _) W_h
lemma u2_le : ∫ ω, uR h1 h2 ω ^ 2 ∂P ≤ ∫ ω, φ ω ^ 2 ∂P := by
  rw [u2, ← gc_nsq (P := P) h1 h2, uA, uB, cl_u (bmc h1 h2) (gc_ae h1 h2)]
  exact pow_le_pow_left₀ (norm_nonneg _) (rs_norm_le chi_bmr chi_abs _) 2
lemma na_le : n2 P (uA h1 h2) ≤ ‖gc P h1 h2‖ := by
  rw [n2_cl, uA, cl_ua (bmc h1 h2) (gc_ae h1 h2)]
  exact rs_norm_le z1_bmr (fun k => by rw [z1, abs_of_nonneg (rbp_nonneg k)]; exact rbp_le k) _
lemma nb_le : n2 P (uB h1 h2) ≤ ‖gc P h1 h2‖ := by
  rw [n2_cl, uB, cl_ub (bmc h1 h2) (gc_ae h1 h2)]
  exact rs_norm_le zr_bmr (fun k => by rw [zr, abs_of_nonneg (rbp_nonneg k)]; exact rbp_le k) _

/-- the scaled components `u_ρ/t` -/
noncomputable def psA (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) (t : ℝ) : smAlg Ω := ((t⁻¹ : ℝ) : ℂ) • uA h1 h2
noncomputable def psB (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) (t : ℝ) : smAlg Ω := ((t⁻¹ : ℝ) : ℂ) • uB h1 h2

lemma pint {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) (n : ℕ) : Integrable (fun ω => f ω ^ n) P :=
  bint (hf.pow_const n) (B := B ^ n) fun ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) n

/-- the potential energy of `φ` in terms of `u` and `h` -/
lemma bdd_energy_split {r : ℝ} (hr : 0 ≤ r) : (r * ∫ ω, uR h1 h2 ω ^ 2 ∂P - ∫ ω, uR h1 h2 ω ^ 3 ∂P + ∫ ω, uR h1 h2 ω ^ 4 ∂P)
      + ∫ ω, (4 * uR h1 h2 ω ^ 3 - 3 * uR h1 h2 ω ^ 2) * hR h1 h2 ω ∂P - 3 / 8 * ∫ ω, hR h1 h2 ω ^ 2 ∂P ≤ energyF P r φ := by
  rw [energyF_eq (bmem h1 h2)]
  have mu := uR_meas h1 h2
  have mh := hR_meas h1 h2
  have bu := uR_le h1 h2
  have bh := hR_le h1 h2
  have i2 := pint (P := P) mu bu 2
  have i3 := pint (P := P) mu bu 3
  have i4 := pint (P := P) mu bu 4
  have j2 := pint (P := P) mh bh 2
  have ig : Integrable (fun ω => (4 * uR h1 h2 ω ^ 3 - 3 * uR h1 h2 ω ^ 2) * hR h1 h2 ω) P :=
    ((i3.const_mul 4).sub (i2.const_mul 3)).mul_bdd (c := M + 2 * (M * Kc)) mh.aestronglyMeasurable (Eventually.of_forall bh)
  have iuh : Integrable (fun ω => uR h1 h2 ω * hR h1 h2 ω) P := (bint mu bu).mul_bdd (c := M + 2 * (M * Kc)) mh.aestronglyMeasurable (Eventually.of_forall bh)
  have p2 := pint (P := P) h1 h2 2
  have p3 := pint (P := P) h1 h2 3
  have p4 := pint (P := P) h1 h2 4
  have e : ∀ ω, φ ω = uR h1 h2 ω + hR h1 h2 ω := fun ω => by rw [hR]; ring
  have a1 : (∫ ω, uR h1 h2 ω ^ 4 ∂P - ∫ ω, uR h1 h2 ω ^ 3 ∂P + ∫ ω, (4 * uR h1 h2 ω ^ 3 - 3 * uR h1 h2 ω ^ 2) * hR h1 h2 ω ∂P - 3 / 8 * ∫ ω, hR h1 h2 ω ^ 2 ∂P)
      ≤ ∫ ω, φ ω ^ 4 ∂P - ∫ ω, φ ω ^ 3 ∂P := by
    have k1 : Integrable (fun ω => uR h1 h2 ω ^ 4 - uR h1 h2 ω ^ 3) P := i4.sub i3
    have k2 : Integrable (fun ω => uR h1 h2 ω ^ 4 - uR h1 h2 ω ^ 3 + (4 * uR h1 h2 ω ^ 3 - 3 * uR h1 h2 ω ^ 2) * hR h1 h2 ω) P := k1.add ig
    rw [← integral_const_mul, ← integral_sub i4 i3, ← integral_add k1 ig, ← integral_sub k2 (j2.const_mul _), ← integral_sub p4 p3]
    refine integral_mono (k2.sub (j2.const_mul _)) (p4.sub p3) fun ω => ?_
    have := bdd_pot_split (uR h1 h2 ω) (hR h1 h2 ω)
    simp only [e ω]; exact this
  have a2 : ∫ ω, φ ω ^ 2 ∂P = ∫ ω, uR h1 h2 ω ^ 2 ∂P + 2 * ∫ ω, uR h1 h2 ω * hR h1 h2 ω ∂P + ∫ ω, hR h1 h2 ω ^ 2 ∂P := by
    have k1 : Integrable (fun ω => uR h1 h2 ω ^ 2 + 2 * (uR h1 h2 ω * hR h1 h2 ω)) P := i2.add (iuh.const_mul 2)
    rw [← integral_const_mul, ← integral_add i2 (iuh.const_mul 2), ← integral_add k1 j2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [e ω]; ring
  have a3 := uh_nonneg (P := P) h1 h2
  have a4 : 0 ≤ ∫ ω, hR h1 h2 ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  rw [a2]
  have := mul_nonneg hr a3
  have := mul_nonneg hr a4
  linarith

lemma cross_ge : -((4 * (2 * (M * Kc)) ^ 2 + 3 * (2 * (M * Kc))) * √(∫ ω, uR h1 h2 ω ^ 2 ∂P) * √(∫ ω, hR h1 h2 ω ^ 2 ∂P))
    ≤ ∫ ω, (4 * uR h1 h2 ω ^ 3 - 3 * uR h1 h2 ω ^ 2) * hR h1 h2 ω ∂P := by
  have mu := uR_meas h1 h2
  have mh := hR_meas h1 h2
  have bu := uR_le h1 h2
  have bh := hR_le h1 h2
  set B := 2 * (M * Kc) with hB
  have hG : ∀ ω, (4 * uR h1 h2 ω ^ 3 - 3 * uR h1 h2 ω ^ 2) ^ 2 ≤ (4 * B ^ 2 + 3 * B) ^ 2 * uR h1 h2 ω ^ 2 := by
    intro ω
    rw [← mul_pow, ← sq_abs, ← sq_abs (_ * uR h1 h2 ω)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have b0 : 0 ≤ B := (abs_nonneg _).trans (bu ω)
    rw [show 4 * uR h1 h2 ω ^ 3 - 3 * uR h1 h2 ω ^ 2 = (4 * uR h1 h2 ω ^ 2 - 3 * uR h1 h2 ω) * uR h1 h2 ω by ring, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
    rw [abs_of_nonneg (show 0 ≤ 4 * B ^ 2 + 3 * B by positivity), abs_mul, abs_mul, abs_pow, abs_of_pos (show (0 : ℝ) < 4 by norm_num), abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have := pow_le_pow_left₀ (abs_nonneg _) (bu ω) 2
    have := bu ω
    linarith
  have mG : Measurable fun ω => 4 * uR h1 h2 ω ^ 3 - 3 * uR h1 h2 ω ^ 2 := ((mu.pow_const 3).const_mul 4).sub ((mu.pow_const 2).const_mul 3)
  have hGb : ∀ ω, |4 * uR h1 h2 ω ^ 3 - 3 * uR h1 h2 ω ^ 2| ≤ |(4 * B ^ 2 + 3 * B)| * B := fun ω => by
    have h := sq_le_sq.1 (hG ω |>.trans_eq (mul_pow _ _ 2).symm)
    rw [abs_mul (4 * B ^ 2 + 3 * B)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (bu ω) (abs_nonneg _))
  have c := cs_real (μ := P) (MemLp.of_bound mG.aestronglyMeasurable _ (Eventually.of_forall hGb)) (MemLp.of_bound mh.aestronglyMeasurable _ (Eventually.of_forall bh))
  have d : ∫ ω, (4 * uR h1 h2 ω ^ 3 - 3 * uR h1 h2 ω ^ 2) ^ 2 ∂P ≤ (4 * B ^ 2 + 3 * B) ^ 2 * ∫ ω, uR h1 h2 ω ^ 2 ∂P := by
    rw [← integral_const_mul]
    exact integral_mono (pint mG hGb 2) ((pint mu bu 2).const_mul _) hG
  have hU : 0 ≤ ∫ ω, uR h1 h2 ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hH : 0 ≤ ∫ ω, hR h1 h2 ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have b0 : 0 ≤ 4 * B ^ 2 + 3 * B := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    have := (abs_nonneg _).trans (bu ω); positivity
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).1
  rw [mul_pow, mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hH]
  exact c.trans (mul_le_mul_of_nonneg_right d hH)
end

/-- **Theorem 9.4** (bounded fields), with all constants proportional to the mean square: for `|φ| ≤ M`, `C ≥ C₀`,
`r = r(t)` with `t ∈ [4/141, 22/705]`,
`E_{r,C}(φ) ≥ e(r) + t³ Σ_t[u/t] + (C/2) (𝔼(Lu)² + 𝔼(Lh)²) - (K/C) 𝔼φ²`. -/
theorem bounded_core {M : ℝ} (hM : 0 ≤ M) : ∃ K C₀ : ℝ, 0 ≤ K ∧ 1 ≤ C₀ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ) (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M), elast P φ ≠ ∞ →
      ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 → ∀ C : ℝ, C₀ ≤ C →
        eOf t + t ^ 3 * Sg P t (psA h1 h2 t) (psB h1 h2 t) + C / 2 * (EU P φ + EH P φ) - K / C * ∫ ω, φ ω ^ 2 ∂P ≤ C * (elast P φ).toReal + energyF P (rOf t) φ := by
  obtain ⟨K, hK, h⟩ := Pt_Sg.{u} (M := 36 * (M * Kc)) (by have := Kc_nonneg; positivity)
  set K2 := 4 * (2 * (M * Kc)) ^ 2 + 3 * (2 * (M * Kc)) with hK2
  have hK2' : 0 ≤ K2 := by have := Kc_nonneg; positivity
  refine ⟨(4 * K) ^ 2 / 2 + K2 ^ 2 * 200000 ^ 2, 3 / 2 * 200000 ^ 2, by positivity, by norm_num, fun Ω _ _ _ P _ _ φ h1 h2 hE t ht1 ht2 C hC => ?_⟩
  have ht : 0 < t := by linarith
  have hr : 0 ≤ rOf t := by unfold rOf; nlinarith
  have hC0 : 0 < C := by linarith [show (0 : ℝ) < 3 / 2 * 200000 ^ 2 by norm_num]
  have s1 := bdd_energy_split (P := P) h1 h2 hr
  have s2 := cross_ge (P := P) h1 h2
  have s3 := split_le hE
  have s4 := h2_le (P := P) h1 h2 hE
  have s5 := u2_le (P := P) h1 h2
  have s6 := Pt_scale (P := P) (cju h1 h2) ht
  have tinv : |t⁻¹| ≤ 36 := by rw [abs_of_pos (inv_pos.2 ht)]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have s7 := h Ω P (psA h1 h2 t) (psB h1 h2 t) (near2_smul (nearAB h1 h2) _)
    (fun ω => by
      change ‖((t⁻¹ : ℝ) : ℂ) * (uA h1 h2).1 ω‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul tinv (ua_le (bmc h1 h2) hM ω) (norm_nonneg _) (by norm_num))
    (fun ω => by
      change ‖((t⁻¹ : ℝ) : ℂ) * (uB h1 h2).1 ω‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul tinv (ub_le (bmc h1 h2) hM ω) (norm_nonneg _) (by norm_num)) t ht1 ht2
  have s8 : dfc P (uA h1 h2) (uB h1 h2) ≤ 2 * √(EU P φ) := by
    have := dfc_le (bmc h1 h2) (gc_ae (P := P) h1 h2) (by rw [gc_spec]; exact (W_int hE).1)
    rwa [gc_spec] at this
  have s9 := na_le (P := P) h1 h2
  have s10 := nb_le (P := P) h1 h2
  have s11 := gc_nsq (P := P) h1 h2
  set N := ‖gc P h1 h2‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  set X := √(EU P φ) with hX
  set Y := √(EH P φ) with hY
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have eX : X ^ 2 = EU P φ := Real.sq_sqrt (EU_nonneg φ)
  have eY : Y ^ 2 = EH P φ := Real.sq_sqrt (EH_nonneg φ)
  set H := √(∫ ω, hR h1 h2 ω ^ 2 ∂P) with hH
  have eH : H ^ 2 = ∫ ω, hR h1 h2 ω ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)
  have hU : √(∫ ω, uR h1 h2 ω ^ 2 ∂P) ≤ N := by rw [← Real.sqrt_sq hN0, s11]; exact Real.sqrt_le_sqrt s5
  have a := absorb (K1 := 4 * K) (K2 := K2) (w := 200000 ^ 2) (by norm_num) (C := C) (X := X) (Y := Y) (N := N) (H := H) hC0 hC hY0 (Real.sqrt_nonneg _) (by rw [eH, eY]; exact s4) hK2' hN0
  -- the remainder of the certificate
  have b1 : t ^ 3 * (dfc P (psA h1 h2 t) (psB h1 h2 t) * (n2 P (psA h1 h2 t) + n2 P (psB h1 h2 t))) ≤ 4 * X * N := by
    rw [psA, psB, dfc_smul, n2_smul, n2_smul, abs_of_pos (inv_pos.2 ht)]
    have e : t ^ 3 * (t⁻¹ * dfc P (uA h1 h2) (uB h1 h2) * (t⁻¹ * n2 P (uA h1 h2) + t⁻¹ * n2 P (uB h1 h2))) = t * (dfc P (uA h1 h2) (uB h1 h2) * (n2 P (uA h1 h2) + n2 P (uB h1 h2))) := by
      field_simp
    rw [e]
    have c1 : dfc P (uA h1 h2) (uB h1 h2) * (n2 P (uA h1 h2) + n2 P (uB h1 h2)) ≤ 2 * X * (2 * N) :=
      mul_le_mul s8 (by linarith) (add_nonneg (n2_nonneg _ _) (n2_nonneg _ _)) (by positivity)
    have c2 : 0 ≤ dfc P (uA h1 h2) (uB h1 h2) * (n2 P (uA h1 h2) + n2 P (uB h1 h2)) := mul_nonneg (dfc_nonneg _ _ _) (add_nonneg (n2_nonneg _ _) (n2_nonneg _ _))
    refine (mul_le_of_le_one_left c2 (by linarith)).trans (c1.trans_eq (by ring))
  have b2 : t ^ 3 * Sg P t (psA h1 h2 t) (psB h1 h2 t) - 4 * K * X * N ≤ t ^ 3 * Pt P t (psA h1 h2 t + psB h1 h2 t) := by
    have c1 := (abs_le.1 s7).2
    have c2 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ t ^ 3 by positivity)
    have c3 := mul_le_mul_of_nonneg_left b1 hK
    nlinarith
  have b3 : t ^ 3 * Pt P t (psA h1 h2 t + psB h1 h2 t) = rOf t * ∫ ω, uR h1 h2 ω ^ 2 ∂P - ∫ ω, uR h1 h2 ω ^ 3 ∂P + ∫ ω, uR h1 h2 ω ^ 4 ∂P - eOf t := by
    rw [psA, psB, ← smul_add]; exact s6
  have b4 : K2 * √(∫ ω, uR h1 h2 ω ^ 2 ∂P) * H ≤ K2 * N * H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hK2') (Real.sqrt_nonneg _)
  have b5 := mul_le_mul_of_nonneg_left s3 hC0.le
  rw [← s11]
  rw [eX, eY] at a
  rw [← eH] at s1
  linarith
end Dodecagonal
