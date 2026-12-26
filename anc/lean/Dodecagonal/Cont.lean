import Dodecagonal.Split2

/-! # The certificate on and near the two circles (Theorem 8.1, for bounded real fields)

`Σ_t` is the sum of squares `SQ` of the certificate, divided by the common denominator, interpolated between the two
certificates at `t = 4/141` and `t = 22/705`. -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped SchwartzMap InnerProductSpace ENNReal

noncomputable def cert1 : Cert (CData1.raw.L : ℝ) (CData1.raw.T : ℝ) := Raw.mkCert CData1.valid
noncomputable def cert2 : Cert (CData2.raw.L : ℝ) (CData2.raw.T : ℝ) := Raw.mkCert CData2.valid

lemma T1_eq : (CData1.raw.T : ℝ) = 3 * (4 / 141) * (CData1.raw.L : ℝ) := by
  have h : 47 * CData1.raw.T = 4 * CData1.raw.L := by decide +kernel
  have h' : (47 : ℝ) * CData1.raw.T = 4 * CData1.raw.L := by exact_mod_cast h
  linarith
lemma T2_eq : (CData2.raw.T : ℝ) = 3 * (22 / 705) * (CData2.raw.L : ℝ) := by
  have h : 235 * CData2.raw.T = 22 * CData2.raw.L := by decide +kernel
  have h' : (235 : ℝ) * CData2.raw.T = 22 * CData2.raw.L := by exact_mod_cast h
  linarith

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- `P_t(ψ) = t 𝔼ψ⁴ - 𝔼ψ³ + (12 - 282 t) 𝔼ψ² + 3384 t - 96` -/
noncomputable def Pt (t : ℝ) (ψ : smAlg Ω) : ℝ :=
  t * ((fieldTr P).tr (ψ * ψ * ψ * ψ)).re - ((fieldTr P).tr (ψ * ψ * ψ)).re + (12 - 282 * t) * ((fieldTr P).tr (ψ * ψ)).re + (3384 * t - 96)

noncomputable def tht (t : ℝ) : ℝ := (705 * t - 20) / 2

/-- the sum of squares `Σ_t[ψ]`, `ψ = a + b` -/
noncomputable def Sg (t : ℝ) (a b : smAlg Ω) : ℝ :=
  (1 - tht t) * ((cert1.SQ (fieldTr P) a b).re / CData1.raw.L) + tht t * ((cert2.SQ (fieldTr P) a b).re / CData2.raw.L)

variable {P}
lemma PtL_re {L T t : ℝ} (hL : 0 < L) (hT : T = 3 * t * L) (ψ : smAlg Ω) : (PtL L T (fieldTr P) ψ).re / L = Pt P t ψ := by
  subst hT
  have e : PtL L (3 * t * L) (fieldTr P) ψ = ((t * L : ℝ) : ℂ) * (fieldTr P).tr (ψ * ψ * ψ * ψ) + ((-L : ℝ) : ℂ) * (fieldTr P).tr (ψ * ψ * ψ)
      + ((L * (12 - 282 * t) : ℝ) : ℂ) * (fieldTr P).tr (ψ * ψ) + ((L * (3384 * t - 96) : ℝ) : ℂ) := by
    rw [PtL, tr_one]; push_cast; ring
  rw [e]
  simp only [add_re, re_ofReal_mul, ofReal_re, Pt]
  field_simp
  ring
lemma Pt_interp (t : ℝ) (ψ : smAlg Ω) : Pt P t ψ = (1 - tht t) * Pt P (4 / 141) ψ + tht t * Pt P (22 / 705) ψ := by
  simp only [Pt, tht]; ring
lemma tht_bds {t : ℝ} (h1 : 4 / 141 ≤ t) (h2 : t ≤ 22 / 705) : 0 ≤ tht t ∧ 0 ≤ 1 - tht t := by
  unfold tht; constructor <;> linarith

variable {a b : smAlg Ω}
/-- **Theorem 8.1 (a)**: `Σ_t ≥ 0`. -/
theorem Sg_nonneg {t : ℝ} (h1 : 4 / 141 ≤ t) (h2 : t ≤ 22 / 705) (n : Near2 a b) : 0 ≤ Sg P t a b := by
  obtain ⟨h3, h4⟩ := tht_bds h1 h2
  exact add_nonneg (mul_nonneg h4 (div_nonneg (SQ_pos cert1 n) cert1.hL.le)) (mul_nonneg h3 (div_nonneg (SQ_pos cert2 n) cert2.hL.le))
end

lemma Cert.rest {L T : ℝ} (Ce : Cert L T) {M : ℝ} (hM : 0 ≤ M) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω), Near2 a b → (∀ ω, ‖a.1 ω‖ ≤ M) → (∀ ω, ‖b.1 ω‖ ≤ M) →
      |(Ce.SQ (fieldTr P) a b).re / L - (PtL L T (fieldTr P) (a + b)).re / L| ≤ K * (dfc P a b * (n2 P a + n2 P b)) := by
  obtain ⟨K, hK, h⟩ := (Cert.identity.{u} Ce).est Cs0 M
  refine ⟨K / L, div_nonneg hK Ce.hL.le, fun Ω _ _ _ P _ _ a b n ha hb => ?_⟩
  have h1 := h Ω P a b ((n.pa.adm ha 1).mono hM fun j k => le_max_left _ _) ((n.pb.adm hb rr).mono hM fun j k => le_max_right _ _)
  have h3 := (Complex.abs_re_le_norm _).trans h1
  rw [← sub_div, abs_div, abs_of_pos Ce.hL, div_mul_eq_mul_div, ← sub_re]
  exact div_le_div_of_nonneg_right h3 Ce.hL.le

/-- **Theorem 8.1 (b)**: `|P_t(ψ) - Σ_t[ψ]| ≤ K ‖ρ(D)ψ‖ ‖ψ‖` for real near-shell fields with `|ψ_ρ| ≤ M`. -/
theorem Pt_Sg {M : ℝ} (hM : 0 ≤ M) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω), Near2 a b → (∀ ω, ‖a.1 ω‖ ≤ M) → (∀ ω, ‖b.1 ω‖ ≤ M) →
      ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 → |Sg P t a b - Pt P t (a + b)| ≤ K * (dfc P a b * (n2 P a + n2 P b)) := by
  obtain ⟨K1, hK1, e1⟩ := Cert.rest.{u} cert1 hM
  obtain ⟨K2, hK2, e2⟩ := Cert.rest.{u} cert2 hM
  refine ⟨K1 + K2, add_nonneg hK1 hK2, fun Ω _ _ _ P _ _ a b n ha hb t h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := tht_bds h1 h2
  have f1 := e1 Ω P a b n ha hb
  have f2 := e2 Ω P a b n ha hb
  rw [PtL_re cert1.hL T1_eq] at f1
  rw [PtL_re cert2.hL T2_eq] at f2
  rw [Pt_interp, Sg]
  have hX : 0 ≤ dfc P a b * (n2 P a + n2 P b) := mul_nonneg (dfc_nonneg _ _ _) (add_nonneg (n2_nonneg _ _) (n2_nonneg _ _))
  set X := dfc P a b * (n2 P a + n2 P b)
  have g1 := abs_le.1 f1
  have g2 := abs_le.1 f2
  have h5 : tht t ≤ 1 := by linarith
  have h6 : 1 - tht t ≤ 1 := by linarith
  have k1 : 0 ≤ K1 * X := mul_nonneg hK1 hX
  have k2 : 0 ≤ K2 * X := mul_nonneg hK2 hX
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left g1.1 h4, mul_le_mul_of_nonneg_left g1.2 h4, mul_le_mul_of_nonneg_left g2.1 h3, mul_le_mul_of_nonneg_left g2.2 h3,
    mul_le_mul_of_nonneg_right h5 k2, mul_le_mul_of_nonneg_right h6 k1]

/-- **Theorem 8.1 (c)**: `P_t(ψ) = Σ_t[ψ] ≥ 0` if `Lψ = 0`. -/
theorem Pt_sharp {Ω : Type u} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
    {a b : smAlg Ω} (n : Near2 a b) (h : dfc P a b = 0) {t : ℝ} (h1 : 4 / 141 ≤ t) (h2 : t ≤ 22 / 705) : Pt P t (a + b) = Sg P t a b ∧ 0 ≤ Pt P t (a + b) := by
  obtain ⟨A, hA⟩ := smAlg.bm a
  obtain ⟨B, hB⟩ := smAlg.bm b
  obtain ⟨K, hK, e⟩ := Pt_Sg.{u} (M := max 0 (max A B)) (le_max_left _ _)
  have h3 := e Ω P a b n (fun ω => (hA.2 ω).trans ((le_max_left _ _).trans (le_max_right _ _))) (fun ω => (hB.2 ω).trans ((le_max_right _ _).trans (le_max_right _ _))) t h1 h2
  rw [h, zero_mul, mul_zero] at h3
  have h4 := abs_nonpos_iff.1 h3
  have h5 := Sg_nonneg (P := P) h1 h2 n
  constructor <;> linarith
end Dodecagonal
