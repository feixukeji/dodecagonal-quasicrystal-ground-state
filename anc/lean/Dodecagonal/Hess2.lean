import Dodecagonal.Hess1
import Dodecagonal.BoundedThm

/-! # The second variation of `P_t` at a sharp field -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped InnerProductSpace ENNReal

section
variable {Ω : Type u} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

lemma near2_add {a b v w : smAlg Ω} (h : Near2 a b) (h' : Near2 v w) : Near2 (a + v) (b + w) where
  ra := by rw [cj_add, h.ra, h'.ra]
  rb := by rw [cj_add, h.rb, h'.rb]
  pa := h.pa.add h'.pa
  pb := h.pb.add h'.pb
lemma dfc_zero {a b : smAlg Ω} (h : dfc P a b = 0) : n2 P (shellOp P 1 a) = 0 ∧ n2 P (shellOp P rr b) = 0 := by
  have h1 := n2_nonneg P (shellOp P 1 a)
  have h2 := n2_nonneg P (shellOp P rr b)
  rw [dfc] at h
  constructor <;> linarith
end

/-- the remainder has no second-order term beyond `K ‖ρ(D)v‖ ‖v‖` -/
lemma Cert.rest2 {L T : ℝ} (Ce : Cert L T) {M : ℝ} (hM : 0 ≤ M) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b v w : smAlg Ω) (M' : ℝ), 0 ≤ M' → Near2 a b → Near2 v w → (∀ ω, ‖a.1 ω‖ ≤ M) → (∀ ω, ‖b.1 ω‖ ≤ M) →
      (∀ ω, ‖v.1 ω‖ ≤ M') → (∀ ω, ‖w.1 ω‖ ≤ M') → dfc P a b = 0 → ∃ c : ℝ, ∀ e : ℝ, |e| * M' ≤ 1 →
        -(e * c) - e ^ 2 * (K * (dfc P v w * (n2 P v + n2 P w))) ≤ (PtL L T (fieldTr P) ((a + b) + (e : ℂ) • (v + w))).re / L := by
  obtain ⟨K, hK, h⟩ := (Cert.identity.{u} Ce).hess Cs0 (M + 1)
  refine ⟨K / L, div_nonneg hK Ce.hL.le, fun Ω _ _ _ P _ _ a b v w M' hM' n n' ha hb hv hw hd => ?_⟩
  have adA : ∀ {x : smAlg Ω} {B : ℝ}, 0 ≤ B → Rp cut1 x → (∀ ω, ‖x.1 ω‖ ≤ B) → Adm P Cs0 B 1 x := fun hB hx h => (hx.adm h 1).mono hB fun j k => le_max_left _ _
  have adB : ∀ {x : smAlg Ω} {B : ℝ}, 0 ≤ B → Rp cutr x → (∀ ω, ‖x.1 ω‖ ≤ B) → Adm P Cs0 B rr x := fun hB hx h => (hx.adm h rr).mono hB fun j k => le_max_right _ _
  obtain ⟨c, hc⟩ := h Ω P a b v w M' (adA (by linarith) n.pa fun ω => (ha ω).trans (by linarith)) (adB (by linarith) n.pb fun ω => (hb ω).trans (by linarith)) (dfc_zero hd).1 (dfc_zero hd).2
    (adA hM' n'.pa hv) (adB hM' n'.pb hw)
  refine ⟨c.re / L, fun e he => ?_⟩
  have bd : ∀ {x y : smAlg Ω}, (∀ ω, ‖x.1 ω‖ ≤ M) → (∀ ω, ‖y.1 ω‖ ≤ M') → ∀ ω, ‖(x + (e : ℂ) • y).1 ω‖ ≤ M + 1 := by
    intro x y hx hy ω
    have h1 : (x + (e : ℂ) • y).1 ω = x.1 ω + (e : ℂ) * y.1 ω := rfl
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add (hx ω) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hy ω) (abs_nonneg _)).trans he
  have nn := near2_add n (near2_smul n' e)
  have h1 := hc e (adA (by linarith) nn.pa (bd ha hv)) (adB (by linarith) nn.pb (bd hb hw))
  have h2 := SQ_pos (P := P) Ce nn
  have h3 := (Complex.abs_re_le_norm _).trans h1
  have e1 : (a + (e : ℂ) • v) + (b + (e : ℂ) • w) = (a + b) + (e : ℂ) • (v + w) := by rw [smul_add]; abel
  have h4 := (le_abs_self _).trans h3
  rw [sub_re, sub_re, e1, re_ofReal_mul] at h4
  rw [le_div_iff₀ Ce.hL]
  have hL := Ce.hL.ne'
  have e2 : (-(e * (c.re / L)) - e ^ 2 * (K / L * (dfc P v w * (n2 P v + n2 P w)))) * L = -(e * c.re) - e ^ 2 * (K * (dfc P v w * (n2 P v + n2 P w))) := by field_simp
  rw [e2]
  linarith

lemma Pt_rest2 {M : ℝ} (hM : 0 ≤ M) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b v w : smAlg Ω) (M' : ℝ), 0 ≤ M' → Near2 a b → Near2 v w → (∀ ω, ‖a.1 ω‖ ≤ M) → (∀ ω, ‖b.1 ω‖ ≤ M) →
      (∀ ω, ‖v.1 ω‖ ≤ M') → (∀ ω, ‖w.1 ω‖ ≤ M') → dfc P a b = 0 → ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 → ∃ c : ℝ, ∀ e : ℝ, |e| * M' ≤ 1 →
        -(e * c) - e ^ 2 * (K * (dfc P v w * (n2 P v + n2 P w))) ≤ Pt P t ((a + b) + (e : ℂ) • (v + w)) := by
  obtain ⟨K1, hK1, e1⟩ := Cert.rest2.{u} cert1 hM
  obtain ⟨K2, hK2, e2⟩ := Cert.rest2.{u} cert2 hM
  refine ⟨K1 + K2, add_nonneg hK1 hK2, fun Ω _ _ _ P _ _ a b v w M' hM' n n' ha hb hv hw hd t h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := tht_bds h1 h2
  obtain ⟨c1, f1⟩ := e1 Ω P a b v w M' hM' n n' ha hb hv hw hd
  obtain ⟨c2, f2⟩ := e2 Ω P a b v w M' hM' n n' ha hb hv hw hd
  refine ⟨(1 - tht t) * c1 + tht t * c2, fun e he => ?_⟩
  have g1 := f1 e he
  have g2 := f2 e he
  rw [PtL_re cert1.hL T1_eq] at g1
  rw [PtL_re cert2.hL T2_eq] at g2
  rw [Pt_interp]
  have hX : 0 ≤ dfc P v w * (n2 P v + n2 P w) := mul_nonneg (dfc_nonneg _ _ _) (add_nonneg (n2_nonneg _ _) (n2_nonneg _ _))
  set X := dfc P v w * (n2 P v + n2 P w)
  have k1 : 0 ≤ e ^ 2 * (K1 * X) := mul_nonneg (sq_nonneg _) (mul_nonneg hK1 hX)
  have k2 : 0 ≤ e ^ 2 * (K2 * X) := mul_nonneg (sq_nonneg _) (mul_nonneg hK2 hX)
  nlinarith [mul_le_mul_of_nonneg_left g1 h4, mul_le_mul_of_nonneg_left g2 h3, mul_le_mul_of_nonneg_right (show tht t ≤ 1 by linarith) k2, mul_le_mul_of_nonneg_right (show 1 - tht t ≤ 1 by linarith) k1]

lemma quad_coef {A1 A2 A3 A4 c D N : ℝ} (hN : 0 ≤ N) (h : ∀ e : ℝ, |e| * N ≤ 1 → -(e * c) - e ^ 2 * D ≤ A1 * e + A2 * e ^ 2 + A3 * e ^ 3 + A4 * e ^ 4) : -D ≤ A2 := by
  by_contra h1
  push Not at h1
  set δ := -D - A2 with hδ
  have hδ0 : 0 < δ := by linarith
  -- a small step
  set e := min (1 / (N + 1)) (min 1 (δ / (2 * (|A4| + 1)))) with he
  have e0 : 0 < e := lt_min (by positivity) (lt_min one_pos (by positivity))
  have e1 : e * N ≤ 1 := by
    have : e ≤ 1 / (N + 1) := min_le_left _ _
    rw [le_div_iff₀ (by linarith)] at this; nlinarith
  have e2 : e ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e * (2 * (|A4| + 1)) ≤ δ := by
    have : e ≤ δ / (2 * (|A4| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have g1 := h e (by rwa [abs_of_pos e0])
  have g2 := h (-e) (by rwa [abs_neg, abs_of_pos e0])
  have g3 : e ^ 2 * δ ≤ A4 * e ^ 4 := by rw [hδ]; nlinarith
  have g4 : A4 * e ^ 4 ≤ |A4| * e ^ 3 := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self A4) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    exact pow_le_pow_of_le_one e0.le e2 (by norm_num)
  have g5 : |A4| * e ^ 3 ≤ e ^ 2 * (δ / 2) := by
    have : e * |A4| ≤ δ / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg e)]
  nlinarith [mul_pos (pow_pos e0 2) hδ0]

section
variable {Ω : Type u} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {φ v : Ω → ℝ} {M M' : ℝ}

lemma chiW_bmr : Bmr fun k => chi k * √(Wsym k) := by
  refine Bmr.of_sq (a := fun k => chi k ^ 2 * Wsym k) ⟨(chi_meas.pow_const 2).mul Wsym_continuous.measurable, 16 * 25, fun k => ?_⟩ (chi_meas.mul Wsym_continuous.measurable.sqrt) fun k => ?_
  · rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Wsym_nonneg k))]
    have h2 := rr_bds
    by_cases h : ‖k‖ ^ 2 ≤ 5
    · have h3 : chi k ^ 2 ≤ 1 := pow_le_one₀ (chi_nonneg k) (chi_le k)
      have h4 : Wsym k ≤ 16 * 25 := by
        rw [Wsym, Q_rr]
        have h5 : 0 ≤ ‖k‖ ^ 2 := sq_nonneg _
        have h6 : (1 - ‖k‖ ^ 2) ^ 2 ≤ 16 := by nlinarith
        have h7 : (rr - ‖k‖ ^ 2) ^ 2 ≤ 25 := by nlinarith
        exact mul_le_mul h6 h7 (sq_nonneg _) (by norm_num)
      nlinarith [Wsym_nonneg k, mul_le_mul_of_nonneg_right h3 (Wsym_nonneg k)]
    · have h3 : chi k = 0 := by
        by_contra h4
        rcases z1_zr k with h5 | h5
        · have h6 : zr k ≠ 0 := fun h7 => h4 (by rw [chi, h5, h7, add_zero])
          have := abs_lt.1 (zr_z k h6); linarith
        · have h6 : z1 k ≠ 0 := fun h7 => h4 (by rw [chi, h5, h7, add_zero])
          have := abs_lt.1 (z1_z k h6); linarith
      rw [h3]; norm_num
  · rw [mul_pow, Real.sq_sqrt (Wsym_nonneg k)]

/-- the defect is controlled by the near part of the elastic energy; no assumption on the total elastic energy -/
lemma dfc_le' (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) : dfc P (uA h1 h2) (uB h1 h2) ≤ 2 * ‖(R2 P).rs (gc P h1 h2) fun k => chi k * √(Wsym k)‖ := by
  have e : ∀ k, (chi k * √(Wsym k)) ^ 2 = chi k ^ 2 * Wsym k := fun k => by rw [mul_pow, Real.sq_sqrt (Wsym_nonneg k)]
  have hn := rs_nsq chiW_bmr (gc P h1 h2)
  have hi := bmr_sq chiW_bmr ((R2 P).spec (gc P h1 h2))
  simp only [e] at hn hi
  have k1 : n2 P (shellOp P 1 (uA h1 h2)) ≤ ‖(R2 P).rs (gc P h1 h2) fun k => chi k * √(Wsym k)‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [hn, n2_cl, shell_op]
    obtain ⟨h2, h3⟩ := nsq_op (P := P) (z1_bmr.bmu.memLp _) (cl_ua (bmc h1 h2) (gc_ae h1 h2)) (Polynomial.X - Polynomial.C 1)
    refine h3.le.trans (integral_mono h2 hi fun k => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact W_a k
  have k2 : n2 P (shellOp P rr (uB h1 h2)) ≤ ‖(R2 P).rs (gc P h1 h2) fun k => chi k * √(Wsym k)‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [hn, n2_cl, shell_op]
    obtain ⟨h2, h3⟩ := nsq_op (P := P) (zr_bmr.bmu.memLp _) (cl_ub (bmc h1 h2) (gc_ae h1 h2)) (Polynomial.X - Polynomial.C rr)
    refine h3.le.trans (integral_mono h2 hi fun k => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact W_b k
  rw [dfc]; linarith

/-- a sharp field is its own near part -/
lemma uR_sharp (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) (h0 : elast P φ = 0) : uR h1 h2 =ᵐ[P] φ := by
  have hE : elast P φ ≠ ∞ := by rw [h0]; exact ENNReal.zero_ne_top
  have h3 := h2_le (P := P) h1 h2 hE
  have h4 := split_le (P := P) hE
  have h5 := EU_nonneg (P := P) φ
  have h6 := EH_nonneg (P := P) φ
  rw [h0, ENNReal.toReal_zero] at h4
  have h7 : ∫ ω, hR h1 h2 ω ^ 2 ∂P = 0 := le_antisymm (h3.trans (by nlinarith)) (integral_nonneg fun ω => sq_nonneg _)
  have h8 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) (pint (hR_meas h1 h2) (hR_le h1 h2) 2)).1 h7
  filter_upwards [h8] with ω hω
  have h9 : hR h1 h2 ω = 0 := by simpa using hω
  rw [hR] at h9
  linarith
lemma dfc_sharp (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) (h0 : elast P φ = 0) : dfc P (uA h1 h2) (uB h1 h2) = 0 := by
  have hE : elast P φ ≠ ∞ := by rw [h0]; exact ENNReal.zero_ne_top
  have h4 := split_le (P := P) hE
  have h5 := EU_nonneg (P := P) φ
  have h6 := EH_nonneg (P := P) φ
  rw [h0, ENNReal.toReal_zero] at h4
  have h7 := dfc_le' (P := P) h1 h2
  have h8 := rs_nsq chiW_bmr (gc P h1 h2)
  have e : ∀ k, (chi k * √(Wsym k)) ^ 2 = chi k ^ 2 * Wsym k := fun k => by rw [mul_pow, Real.sq_sqrt (Wsym_nonneg k)]
  simp only [e] at h8
  rw [gc_spec] at h8
  have h9 : ‖(R2 P).rs (gc P h1 h2) fun k => chi k * √(Wsym k)‖ = 0 := by
    have : ‖(R2 P).rs (gc P h1 h2) fun k => chi k * √(Wsym k)‖ ^ 2 = 0 := by rw [h8]; exact le_antisymm (by linarith [show EU P φ = ∫ k, chi k ^ 2 * Wsym k ∂(spm P φ) from rfl]) (integral_nonneg fun k => mul_nonneg (sq_nonneg _) (Wsym_nonneg k))
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  rw [h9, mul_zero] at h7
  exact le_antisymm h7 (dfc_nonneg _ _ _)
end

/-- **second variation, near part, bounded perturbations** -/
theorem hess_near {M : ℝ} (hM : 0 ≤ M) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ v : Ω → ℝ) (M' : ℝ) (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M) (h1' : Measurable v) (h2' : ∀ ω, |v ω| ≤ M'),
      elast P φ = 0 → ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 → energyF P (rOf t) φ = eOf t →
        -(K * (‖(R2 P).rs (gc P h1' h2') fun k => chi k * √(Wsym k)‖ * ‖gc P h1' h2'‖)) ≤ ∫ ω, (2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2) * uR h1' h2' ω ^ 2 ∂P := by
  obtain ⟨K, hK, h⟩ := Pt_rest2.{u} (M := 36 * (M * Kc)) (by have := Kc_nonneg; positivity)
  refine ⟨8 * K, by positivity, fun Ω _ _ _ P _ _ φ v M' h1 h2 h1' h2' h0 t ht1 ht2 hen => ?_⟩
  have ht : 0 < t := by linarith
  have tinv : |t⁻¹| ≤ 36 := by rw [abs_of_pos (inv_pos.2 ht)]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hM' := M_nonneg h2' ω₀
  have scl : ∀ (x : smAlg Ω) {B : ℝ}, (∀ ω, ‖x.1 ω‖ ≤ B) → ∀ ω, ‖(((t⁻¹ : ℝ) : ℂ) • x).1 ω‖ ≤ 36 * B := by
    intro x B hx ω
    change ‖((t⁻¹ : ℝ) : ℂ) * x.1 ω‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul tinv (hx ω) (norm_nonneg _) (by norm_num)
  obtain ⟨c, hc⟩ := h Ω P (psA h1 h2 t) (psB h1 h2 t) (psA h1' h2' t) (psB h1' h2' t) (36 * (M' * Kc)) (by have := Kc_nonneg; positivity) (near2_smul (nearAB h1 h2) _) (near2_smul (nearAB h1' h2') _)
    (scl _ (ua_le (bmc h1 h2) hM)) (scl _ (ub_le (bmc h1 h2) hM)) (scl _ (ua_le (bmc h1' h2') hM')) (scl _ (ub_le (bmc h1' h2') hM'))
    (by rw [psA, psB, dfc_smul, dfc_sharp h1 h2 h0, mul_zero]) t ht1 ht2
  set u := uR h1 h2 with hu
  set y := uR h1' h2' with hy
  have mu : Measurable u := uR_meas h1 h2
  have my : Measurable y := uR_meas h1' h2'
  have bu := uR_le h1 h2
  have byy := uR_le h1' h2'
  have hu0 : u =ᵐ[P] φ := uR_sharp h1 h2 h0
  -- the energy along the line
  have hreal : ∀ e : ℝ, cj ((uA h1 h2 + uB h1 h2) + (e : ℂ) • (uA h1' h2' + uB h1' h2')) = (uA h1 h2 + uB h1 h2) + (e : ℂ) • (uA h1' h2' + uB h1' h2') := by
    intro e; rw [cj_add, cj_smul, conj_ofReal, cju, cju]
  have hval : ∀ (e : ℝ) ω, reS ((uA h1 h2 + uB h1 h2) + (e : ℂ) • (uA h1' h2' + uB h1' h2')) ω = u ω + e * y ω := by
    intro e ω
    have e1 : ((uA h1 h2 + uB h1 h2) + (e : ℂ) • (uA h1' h2' + uB h1' h2') : smAlg Ω).1 ω = (uA h1 h2 + uB h1 h2 : smAlg Ω).1 ω + (e : ℂ) * (uA h1' h2' + uB h1' h2' : smAlg Ω).1 ω := rfl
    rw [reS, e1, uR_eq, uR_eq, ← ofReal_mul, ← ofReal_add, ofReal_re]
  have hI : ∀ i j : ℕ, Integrable (fun ω => u ω ^ i * y ω ^ j) P := by
    intro i j
    refine Integrable.of_bound ((mu.pow_const i).mul (my.pow_const j)).aestronglyMeasurable ((2 * (M * Kc)) ^ i * (2 * (M' * Kc)) ^ j) (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (bu ω) i) (pow_le_pow_left₀ (abs_nonneg _) (byy ω) j) (by positivity) (pow_nonneg ((abs_nonneg _).trans (bu ω)) i)
  set J : ℕ → ℕ → ℝ := fun i j => ∫ ω, u ω ^ i * y ω ^ j ∂P with hJ
  have E2 : ∀ e : ℝ, ∫ ω, (u ω + e * y ω) ^ 2 ∂P = J 2 0 + 2 * e * J 1 1 + e ^ 2 * J 0 2 := by
    intro e
    have e1 : ∀ ω, (u ω + e * y ω) ^ 2 = (u ω ^ 2 * y ω ^ 0 + (2 * e) * (u ω ^ 1 * y ω ^ 1)) + e ^ 2 * (u ω ^ 0 * y ω ^ 2) := fun ω => by ring
    have i1 : Integrable (fun ω => u ω ^ 2 * y ω ^ 0 + (2 * e) * (u ω ^ 1 * y ω ^ 1)) P := (hI 2 0).add ((hI 1 1).const_mul _)
    simp only [e1]
    rw [integral_add i1 ((hI 0 2).const_mul _), integral_add (hI 2 0) ((hI 1 1).const_mul _), integral_const_mul, integral_const_mul]
  have E3 : ∀ e : ℝ, ∫ ω, (u ω + e * y ω) ^ 3 ∂P = J 3 0 + 3 * e * J 2 1 + 3 * e ^ 2 * J 1 2 + e ^ 3 * J 0 3 := by
    intro e
    have e1 : ∀ ω, (u ω + e * y ω) ^ 3 = ((u ω ^ 3 * y ω ^ 0 + (3 * e) * (u ω ^ 2 * y ω ^ 1)) + (3 * e ^ 2) * (u ω ^ 1 * y ω ^ 2)) + e ^ 3 * (u ω ^ 0 * y ω ^ 3) := fun ω => by ring
    have i1 : Integrable (fun ω => u ω ^ 3 * y ω ^ 0 + (3 * e) * (u ω ^ 2 * y ω ^ 1)) P := (hI 3 0).add ((hI 2 1).const_mul _)
    have i2 : Integrable (fun ω => (u ω ^ 3 * y ω ^ 0 + (3 * e) * (u ω ^ 2 * y ω ^ 1)) + (3 * e ^ 2) * (u ω ^ 1 * y ω ^ 2)) P := i1.add ((hI 1 2).const_mul _)
    simp only [e1]
    rw [integral_add i2 ((hI 0 3).const_mul _), integral_add i1 ((hI 1 2).const_mul _), integral_add (hI 3 0) ((hI 2 1).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
  have E4 : ∀ e : ℝ, ∫ ω, (u ω + e * y ω) ^ 4 ∂P = J 4 0 + 4 * e * J 3 1 + 6 * e ^ 2 * J 2 2 + 4 * e ^ 3 * J 1 3 + e ^ 4 * J 0 4 := by
    intro e
    have e1 : ∀ ω, (u ω + e * y ω) ^ 4 = (((u ω ^ 4 * y ω ^ 0 + (4 * e) * (u ω ^ 3 * y ω ^ 1)) + (6 * e ^ 2) * (u ω ^ 2 * y ω ^ 2)) + (4 * e ^ 3) * (u ω ^ 1 * y ω ^ 3)) + e ^ 4 * (u ω ^ 0 * y ω ^ 4) := fun ω => by ring
    have i1 : Integrable (fun ω => u ω ^ 4 * y ω ^ 0 + (4 * e) * (u ω ^ 3 * y ω ^ 1)) P := (hI 4 0).add ((hI 3 1).const_mul _)
    have i2 : Integrable (fun ω => (u ω ^ 4 * y ω ^ 0 + (4 * e) * (u ω ^ 3 * y ω ^ 1)) + (6 * e ^ 2) * (u ω ^ 2 * y ω ^ 2)) P := i1.add ((hI 2 2).const_mul _)
    have i3 : Integrable (fun ω => ((u ω ^ 4 * y ω ^ 0 + (4 * e) * (u ω ^ 3 * y ω ^ 1)) + (6 * e ^ 2) * (u ω ^ 2 * y ω ^ 2)) + (4 * e ^ 3) * (u ω ^ 1 * y ω ^ 3)) P := i2.add ((hI 1 3).const_mul _)
    simp only [e1]
    rw [integral_add i3 ((hI 0 4).const_mul _), integral_add i2 ((hI 1 3).const_mul _), integral_add i1 ((hI 2 2).const_mul _), integral_add (hI 4 0) ((hI 3 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hline : ∀ e : ℝ, t ^ 3 * Pt P t ((psA h1 h2 t + psB h1 h2 t) + (e : ℂ) • (psA h1' h2' t + psB h1' h2' t))
      = (rOf t * (2 * J 1 1) - 3 * J 2 1 + 4 * J 3 1) * e + (rOf t * J 0 2 - 3 * J 1 2 + 6 * J 2 2) * e ^ 2 + (-J 0 3 + 4 * J 1 3) * e ^ 3 + J 0 4 * e ^ 4 := by
    intro e
    have e1 : (psA h1 h2 t + psB h1 h2 t) + (e : ℂ) • (psA h1' h2' t + psB h1' h2' t) = ((t⁻¹ : ℝ) : ℂ) • ((uA h1 h2 + uB h1 h2) + (e : ℂ) • (uA h1' h2' + uB h1' h2')) := by
      simp only [psA, psB, smul_add, smul_smul, mul_comm (e : ℂ)]
    rw [e1, Pt_scale (hreal e) ht]
    simp only [hval]
    rw [E2, E3, E4]
    have h3 : rOf t * J 2 0 - J 3 0 + J 4 0 = eOf t := by
      rw [← hen, energyF_eq (bmem h1 h2)]
      have g : ∀ n : ℕ, J n 0 = ∫ ω, φ ω ^ n ∂P := fun n => integral_congr_ae (hu0.mono fun ω hω => by simp only [hω, pow_zero, mul_one])
      rw [g, g, g]
    linarith
  have key := quad_coef (N := 36 * (M' * Kc)) (c := t ^ 3 * c) (D := t ^ 3 * (K * (dfc P (psA h1' h2' t) (psB h1' h2' t) * (n2 P (psA h1' h2' t) + n2 P (psB h1' h2' t)))))
    (by have := Kc_nonneg; positivity) (fun e he => by
      rw [← hline e]
      have g1 := mul_le_mul_of_nonneg_left (hc e he) (show 0 ≤ t ^ 3 by positivity)
      linarith)
  have hd := dfc_le' (P := P) h1' h2'
  have s9 := na_le (P := P) h1' h2'
  have s10 := nb_le (P := P) h1' h2'
  set N := ‖gc P h1' h2'‖
  set X := ‖(R2 P).rs (gc P h1' h2') fun k => chi k * √(Wsym k)‖
  have hX0 : 0 ≤ X := norm_nonneg _
  have hN0 : 0 ≤ N := norm_nonneg _
  have b1 : t ^ 3 * (dfc P (psA h1' h2' t) (psB h1' h2' t) * (n2 P (psA h1' h2' t) + n2 P (psB h1' h2' t))) ≤ 4 * X * N := by
    rw [psA, psB, dfc_smul, n2_smul, n2_smul, abs_of_pos (inv_pos.2 ht)]
    have e : t ^ 3 * (t⁻¹ * dfc P (uA h1' h2') (uB h1' h2') * (t⁻¹ * n2 P (uA h1' h2') + t⁻¹ * n2 P (uB h1' h2'))) = t * (dfc P (uA h1' h2') (uB h1' h2') * (n2 P (uA h1' h2') + n2 P (uB h1' h2'))) := by
      field_simp
    rw [e]
    have c1 : dfc P (uA h1' h2') (uB h1' h2') * (n2 P (uA h1' h2') + n2 P (uB h1' h2')) ≤ 2 * X * (2 * N) :=
      mul_le_mul hd (by linarith) (add_nonneg (n2_nonneg _ _) (n2_nonneg _ _)) (by positivity)
    have c2 : 0 ≤ dfc P (uA h1' h2') (uB h1' h2') * (n2 P (uA h1' h2') + n2 P (uB h1' h2')) := mul_nonneg (dfc_nonneg _ _ _) (add_nonneg (n2_nonneg _ _) (n2_nonneg _ _))
    refine (mul_le_of_le_one_left c2 (by linarith)).trans (c1.trans_eq (by ring))
  have b2 := mul_le_mul_of_nonneg_left b1 hK
  have b3 : ∫ ω, (2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2) * y ω ^ 2 ∂P = 2 * (rOf t * J 0 2 - 3 * J 1 2 + 6 * J 2 2) := by
    have e1 : ∀ᵐ ω ∂P, (2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2) * y ω ^ 2 = ((2 * rOf t) * (u ω ^ 0 * y ω ^ 2) + (-6) * (u ω ^ 1 * y ω ^ 2)) + 12 * (u ω ^ 2 * y ω ^ 2) := by
      filter_upwards [hu0] with ω hω
      rw [hω]; ring
    have i1 : Integrable (fun ω => (2 * rOf t) * (u ω ^ 0 * y ω ^ 2) + (-6) * (u ω ^ 1 * y ω ^ 2)) P := ((hI 0 2).const_mul _).add ((hI 1 2).const_mul _)
    rw [integral_congr_ae e1, integral_add i1 ((hI 2 2).const_mul _), integral_add ((hI 0 2).const_mul _) ((hI 1 2).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  rw [b3]
  linarith
end Dodecagonal
