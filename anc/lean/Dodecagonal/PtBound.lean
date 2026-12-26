import Dodecagonal.PosSQ
import Dodecagonal.CVal1
import Dodecagonal.CVal2

/-! # `P_t ≥ - K (shell defect) (norm)` for real fields near the two circles -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped SchwartzMap InnerProductSpace ENNReal

/-- the defect of the two shell equations -/
noncomputable def dfc {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω) : ℝ :=
  n2 P (shellOp P 1 a) + n2 P (shellOp P rr b)
lemma dfc_nonneg {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω) : 0 ≤ dfc P a b :=
  add_nonneg (n2_nonneg _ _) (n2_nonneg _ _)

theorem Nul.est {Φ : Fnl.{u}} (h : Nul Φ) (Cs : ℕ → ℕ → ℝ) (M : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω), Adm P Cs M 1 a → Adm P Cs M rr b →
      ‖Φ (smAlg Ω) (fieldTr P) a b‖ ≤ K * (dfc P a b * (n2 P a + n2 P b)) := by
  induction h with
  | @form n ty m hm hn =>
    have hI : ∀ i : Fin n, ∃ j, j ≠ i := fun i => by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne i
    obtain ⟨K, hK, h⟩ := ideal_est.{u} hI hm Cs M
    refine ⟨K * (n * n), by positivity, fun Ω _ _ _ P _ _ a b ha hb => ?_⟩
    have h1 := h Ω P (fun i => cond (ty i) b a) (fun i => by cases ty i; exacts [ha, hb])
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have e1 : ∑ i, n2 P (shellOp P (rsq (ty i)) (cond (ty i) b a)) ≤ n * dfc P a b := by
      refine (Finset.sum_le_card_nsmul Finset.univ _ (dfc P a b) fun i _ => ?_).trans_eq (by simp)
      cases ty i
      · exact le_add_of_nonneg_right (n2_nonneg _ _)
      · exact le_add_of_nonneg_left (n2_nonneg _ _)
    have e2 : ∑ i, n2 P (cond (ty i) b a) ≤ n * (n2 P a + n2 P b) := by
      refine (Finset.sum_le_card_nsmul Finset.univ _ (n2 P a + n2 P b) fun i _ => ?_).trans_eq (by simp [mul_add])
      cases ty i
      · exact le_add_of_nonneg_right (n2_nonneg _ _)
      · exact le_add_of_nonneg_left (n2_nonneg _ _)
    refine (mul_le_mul e1 e2 (Finset.sum_nonneg fun _ _ => n2_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) (dfc_nonneg _ _ _))).trans_eq (by ring)
  | add _ _ ih1 ih2 =>
    obtain ⟨K1, h1, e1⟩ := ih1
    obtain ⟨K2, h2, e2⟩ := ih2
    refine ⟨K1 + K2, by positivity, fun Ω _ _ _ P _ _ a b ha hb => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (e1 Ω P a b ha hb) (e2 Ω P a b ha hb))
  | smul c _ ih =>
    obtain ⟨K1, h1, e1⟩ := ih
    refine ⟨‖c‖ * K1, by positivity, fun Ω _ _ _ P _ _ a b ha hb => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (e1 Ω P a b ha hb) (norm_nonneg _)

/-- the jet constants of the two cut-offs -/
noncomputable def Cs0 (j k : ℕ) : ℝ := max (∫ y, ‖jK cut1 j k y‖) (∫ y, ‖jK cutr j k y‖)

lemma Adm.mono {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
    {Cs Cs' : ℕ → ℕ → ℝ} {M ρ : ℝ} {f : smAlg Ω} (h : Adm P Cs M ρ f) (hM : 0 ≤ M) (hC : ∀ j k, Cs j k ≤ Cs' j k) : Adm P Cs' M ρ f where
  l2 j k := (h.l2 j k).trans (mul_le_mul_of_nonneg_right (hC j k) (n2_nonneg _ _))
  l2' j k := (h.l2' j k).trans (mul_le_mul_of_nonneg_right (hC j k) (n2_nonneg _ _))
  sup j k ω := (h.sup j k ω).trans (mul_le_mul_of_nonneg_right (hC j k) hM)

/-- **the lower bound of `P_t` near the shells** (multiplied by `L`) -/
theorem PtL_ge {L T : ℝ} (Ce : Cert L T) {M : ℝ} (hM : 0 ≤ M) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω), Near2 a b → (∀ ω, ‖a.1 ω‖ ≤ M) → (∀ ω, ‖b.1 ω‖ ≤ M) →
      -(K * (dfc P a b * (n2 P a + n2 P b))) ≤ (PtL L T (fieldTr P) (a + b)).re := by
  obtain ⟨K, hK, h⟩ := (Cert.identity.{u} Ce).est Cs0 M
  refine ⟨K, hK, fun Ω _ _ _ P _ _ a b n ha hb => ?_⟩
  have h1 := h Ω P a b ((n.pa.adm ha 1).mono hM fun j k => le_max_left _ _) ((n.pb.adm hb rr).mono hM fun j k => le_max_right _ _)
  have h2 := SQ_pos (P := P) Ce n
  have h3 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h1)
  rw [sub_re] at h3
  linarith
end Dodecagonal
