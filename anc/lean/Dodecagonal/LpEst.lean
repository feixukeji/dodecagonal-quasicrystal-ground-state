import Dodecagonal.Near

/-! # `Lᵖ` bounds for averages and Hölder's inequality for products of fields -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set MvPolynomial
open scoped SchwartzMap ENNReal

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- Young's inequality for averages -/
theorem eLpNorm_cv_le (κ : 𝓢(ℂ, ℂ)) {φ : Ω → ℂ} (hφ : Measurable φ) {p : ℝ≥0∞} (h1 : 1 ≤ p) (ht : p ≠ ∞) : eLpNorm (cv κ φ) p P ≤ (∫⁻ y, ‖κ y‖ₑ) * eLpNorm φ p P := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos (by positivity) ht
  have h1' : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ht h1
  have hp0 : p ≠ 0 := by positivity
  set K := ∫⁻ y, ‖κ y‖ₑ with hK
  set ν : Measure ℂ := volume.withDensity fun y => ‖κ y‖ₑ with hν
  have mκ : Measurable fun y => ‖κ y‖ₑ := κ.continuous.measurable.enorm
  have hνu : ν univ = K := by rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have mv : Measurable fun q : ℂ × Ω => ‖φ (q.1 +ᵥ q.2)‖ₑ := (hφ.comp (measurable_fst.vadd measurable_snd)).enorm
  have a1 : ∀ ω, ‖cv κ φ ω‖ₑ ^ p.toReal ≤ K ^ (p.toReal - 1) * ∫⁻ y, ‖φ (y +ᵥ ω)‖ₑ ^ p.toReal ∂ν := by
    intro ω
    have mω : Measurable fun y : ℂ => ‖φ (y +ᵥ ω)‖ₑ := mv.comp measurable_prodMk_right
    have e1 : ‖cv κ φ ω‖ₑ ≤ ∫⁻ y, ‖φ (y +ᵥ ω)‖ₑ ∂ν := by
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      rw [hν, lintegral_withDensity_eq_lintegral_mul _ mκ mω]
      exact lintegral_congr fun y => by simp [enorm_mul]
    have e2 : ∫⁻ y, ‖φ (y +ᵥ ω)‖ₑ ∂ν ≤ (∫⁻ y, ‖φ (y +ᵥ ω)‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) * K ^ (1 - 1 / p.toReal) := by
      have mm : AEStronglyMeasurable (fun y : ℂ => φ (y +ᵥ ω)) ν := (hφ.comp (measurable_id.vadd_const ω)).aestronglyMeasurable
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν) (f := fun y : ℂ => φ (y +ᵥ ω)) h1 mm
      rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ht, hνu, ENNReal.toReal_one, div_one] at h
      exacts [h, mm, mm]
    calc ‖cv κ φ ω‖ₑ ^ p.toReal ≤ ((∫⁻ y, ‖φ (y +ᵥ ω)‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) * K ^ (1 - 1 / p.toReal)) ^ p.toReal := ENNReal.rpow_le_rpow (e1.trans e2) hp.le
      _ = K ^ (p.toReal - 1) * ∫⁻ y, ‖φ (y +ᵥ ω)‖ₑ ^ p.toReal ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one, mul_comm]
        congr 2; field_simp
  have a2 : ∫⁻ ω, ∫⁻ y, ‖φ (y +ᵥ ω)‖ₑ ^ p.toReal ∂ν ∂P = K * ∫⁻ ω, ‖φ ω‖ₑ ^ p.toReal ∂P := by
    haveI : SFinite ν := by rw [hν]; infer_instance
    rw [lintegral_lintegral_swap ((mv.comp measurable_swap).pow_const _).aemeasurable]
    have : ∀ y : ℂ, ∫⁻ ω, ‖φ (y +ᵥ ω)‖ₑ ^ p.toReal ∂P = ∫⁻ ω, ‖φ ω‖ₑ ^ p.toReal ∂P := fun y =>
      (mp_vadd P y).lintegral_comp (hφ.enorm.pow_const p.toReal)
    simp only [this, lintegral_const, hνu, mul_comm]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ht, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ht]
  rotate_left
  · exact hφ.aestronglyMeasurable
  · exact (cv_meas κ hφ).aestronglyMeasurable
  calc (∫⁻ ω, ‖cv κ φ ω‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal) ≤ (K ^ p.toReal * ∫⁻ ω, ‖φ ω‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        refine (lintegral_mono a1).trans ?_
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by rw [hK]; exact κ.integrable.2.ne)), a2, ← mul_assoc]
        refine mul_le_mul_left ?_ _
        refine le_of_eq ?_
        conv_lhs => rw [← ENNReal.rpow_one K, ← ENNReal.rpow_mul, one_mul]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
        congr 1; ring
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Hölder's inequality for a finite product, exponents `1/eᵢ` with `∑ eᵢ = 1` -/
theorem holder_prod {I : Type*} [Fintype I] {f : I → Ω → ℂ} (hf : ∀ i, Measurable (f i)) {e : I → ℝ} (he : ∀ i, 0 < e i) (hs : ∑ i, e i = 1) :
    ∫⁻ ω, ∏ i, ‖f i ω‖ₑ ∂P ≤ ∏ i, eLpNorm (f i) (ENNReal.ofReal (1 / e i)) P := by
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := P) (Finset.univ : Finset I) (f := fun i ω => ‖f i ω‖ₑ ^ (1 / e i)) (fun i _ => ((hf i).enorm.pow_const _).aemeasurable) hs (fun i _ => (he i).le)
  have e1 : ∀ i ω, (‖f i ω‖ₑ ^ (1 / e i)) ^ e i = ‖f i ω‖ₑ := fun i ω => by rw [← ENNReal.rpow_mul, one_div_mul_cancel (he i).ne', ENNReal.rpow_one]
  simp only [e1] at h
  refine h.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
  have hpos : 0 < 1 / e i := by have := he i; positivity
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using he i) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpos.le, one_div_one_div]
  exact (hf i).aestronglyMeasurable

variable (P) in
/-- the `Lᵖ` norm of a smooth field -/
noncomputable def np (p : ℝ≥0∞) (f : smAlg Ω) : ℝ := (eLpNorm f.1 p P).toReal
lemma np_nonneg (p : ℝ≥0∞) (f : smAlg Ω) : 0 ≤ np P p f := ENNReal.toReal_nonneg
lemma np_ne (p : ℝ≥0∞) (f : smAlg Ω) : eLpNorm f.1 p P ≠ ∞ := (smAlg.memLp f p).eLpNorm_ne_top

lemma kk_ne (κ : 𝓢(ℂ, ℂ)) : ∫⁻ y, ‖κ y‖ₑ ≠ ∞ := κ.integrable.2.ne
lemma np_cvs (κ : 𝓢(ℂ, ℂ)) {f : smAlg Ω} {B : ℝ} (hB : Bm B f.1) {p : ℝ≥0∞} (h1 : 1 ≤ p) (ht : p ≠ ∞) : np P p (cvs κ hB) ≤ (∫⁻ y, ‖κ y‖ₑ).toReal * np P p f := by
  rw [np, np, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (kk_ne κ) (np_ne p f)) (eLpNorm_cv_le κ f.2.meas h1 ht)

/-- the constants for the derivatives of a band-limited field -/
noncomputable def Cj (m : Cut0) (j k : ℕ) : ℝ := (∫⁻ y, ‖jK m j k y‖ₑ).toReal
lemma Cj_nonneg (m : Cut0) (j k : ℕ) : 0 ≤ Cj m j k := ENNReal.toReal_nonneg
lemma Rp.jet_np {m : Cut0} {f : smAlg Ω} (h : Rp m f) (j k : ℕ) {p : ℝ≥0∞} (h1 : 1 ≤ p) (ht : p ≠ ∞) : np P p ((fieldTr P).jet j k f) ≤ Cj m j k * np P p f := by
  obtain ⟨B, hB⟩ := smAlg.bm f
  rw [h.jet hB]
  exact np_cvs _ hB h1 ht

lemma one_le_e {e : ℝ} (h : 0 < e) (h1 : e ≤ 1) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / e) := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ h]; linarith)

/-- Hölder's inequality for the mean of a product of smooth fields -/
lemma mean_prod_le {I : Type*} [Fintype I] (f : I → smAlg Ω) {e : I → ℝ} (he : ∀ i, 0 < e i) (hs : ∑ i, e i = 1) :
    ‖meanL P (∏ i, f i)‖ ≤ ∏ i, np P (ENNReal.ofReal (1 / e i)) (f i) := by
  have h1 : ‖meanL P (∏ i, f i)‖ₑ ≤ ∏ i, eLpNorm (f i).1 (ENNReal.ofReal (1 / e i)) P := by
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_congr fun ω => ?_).trans_le (holder_prod (P := P) (f := fun i => (f i).1) (fun i => (f i).2.meas) he hs))
    have e1 : (∏ i, f i : smAlg Ω).1 ω = ∏ i, (f i).1 ω := by
      have : (∏ i, f i : smAlg Ω).1 = ∏ i, (f i).1 := map_prod (smAlg Ω).val f Finset.univ
      rw [this, Finset.prod_apply]
    rw [e1]; simp only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => norm_nonneg _]
  have h2 := ENNReal.toReal_mono (ENNReal.prod_ne_top fun i _ => np_ne _ (f i)) h1
  rw [toReal_enorm, ENNReal.toReal_prod] at h2
  exact h2

/-- the trace of a form with symbol in the ideal, estimated monomial by monomial -/
lemma ideal_sum.{u} {I : Type} [Fintype I] [DecidableEq I] {ρ : I → ℝ} {m : MvPolynomial (I × Bool) ℂ} (hm : m ∈ cirIdeal ρ) (C : (I × Bool →₀ ℕ) → ℝ) (hC : ∀ s, 0 ≤ C s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Type u) [CommRing A] [Algebra ℂ A] (δ : DiffTr A) (f : I → A) (N : I → ℝ),
      (∀ i s, ‖δ.tr (δ.mon (Function.update f i (δ.Z (δ.W (f i)) - (ρ i : ℂ) • f i)) s)‖ ≤ C s * N i) → (∀ i, 0 ≤ N i) → ‖δ.tr (δ.act f m)‖ ≤ K * ∑ i, N i := by
  obtain ⟨n, hn⟩ := act_ideal.{u} hm
  refine ⟨∑ i, ∑ s ∈ (n i).support, ‖(n i).coeff s‖ * C s, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => mul_nonneg (norm_nonneg _) (hC s), fun A _ _ δ f N h hN => ?_⟩
  rw [hn A δ f, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  set g := Function.update f i (δ.Z (δ.W (f i)) - (ρ i : ℂ) • f i) with hg
  have h2 : δ.act g (n i) = ∑ s ∈ (n i).support, (n i).coeff s • δ.mon g s := by
    conv_lhs => rw [(n i).as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => DiffTr.act_monomial _ _ _ _
  rw [h2, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [map_smul, smul_eq_mul, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((h i s).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => hN i) (Finset.mem_univ i)) (hC s)

/-- the exponents: `e₀` for the index `i`, `e₁` for the others -/
noncomputable def ex2 {I : Type} [DecidableEq I] (e₀ e₁ : ℝ) (i l : I) : ℝ := if l = i then e₀ else e₁
lemma ex2_sum {I : Type} [Fintype I] [DecidableEq I] {e₀ e₁ : ℝ} (h : e₀ + (Fintype.card I - 1) * e₁ = 1) (i : I) : ∑ l, ex2 e₀ e₁ i l = 1 := by
  have h1 : ∀ l, ex2 e₀ e₁ i l = e₁ + (if l = i then e₀ - e₁ else 0) := fun l => by rw [ex2]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- the product of norms with the defect in the place `i` -/
noncomputable def Nn (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {I : Type} [Fintype I] [DecidableEq I] (e₀ e₁ : ℝ) (ρ : I → ℝ) (f : I → smAlg Ω) (i : I) : ℝ :=
  np P (ENNReal.ofReal (1 / e₀)) (shellOp P (ρ i) (f i)) * ∏ l ∈ Finset.univ.erase i, np P (ENNReal.ofReal (1 / e₁)) (f l)
lemma Nn_nonneg {I : Type} [Fintype I] [DecidableEq I] (e₀ e₁ : ℝ) (ρ : I → ℝ) (f : I → smAlg Ω) (i : I) : 0 ≤ Nn P e₀ e₁ ρ f i :=
  mul_nonneg (np_nonneg _ _) (Finset.prod_nonneg fun _ _ => np_nonneg _ _)

lemma jets_le {I : Type} [Fintype I] [DecidableEq I] {e₀ e₁ : ℝ} (h0 : 0 < e₀) (h0' : e₀ ≤ 1) (h1 : 0 < e₁) (h1' : e₁ ≤ 1) {ρ : I → ℝ} {c : I → Cut0} {f : I → smAlg Ω} (hf : ∀ i, Rp (c i) (f i)) (i : I) (s : I × Bool →₀ ℕ) :
    ∏ l, np P (ENNReal.ofReal (1 / ex2 e₀ e₁ i l)) ((fieldTr P).jet (s (l, false)) (s (l, true)) (Function.update f i (shellOp P (ρ i) (f i)) l))
      ≤ (∏ l, Cj (c l) (s (l, false)) (s (l, true))) * Nn P e₀ e₁ ρ f i := by
  have h2 : ∏ l, np P (ENNReal.ofReal (1 / ex2 e₀ e₁ i l)) (Function.update f i (shellOp P (ρ i) (f i)) l) = Nn P e₀ e₁ ρ f i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Nn, Function.update_self, ex2, if_pos rfl]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl), ex2, if_neg (Finset.ne_of_mem_erase hl)]
  rw [← h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun l _ => np_nonneg _ _) fun l _ => ?_
  have hr : Rp (c l) (Function.update f i (shellOp P (ρ i) (f i)) l) := by
    by_cases h : l = i
    · subst h; rw [Function.update_self]; exact (((hf l).derL _ _).derL _ _).sub ((hf l).smul _)
    · rw [Function.update_of_ne h]; exact hf l
  have he : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / ex2 e₀ e₁ i l) := by
    rw [ex2]; split_ifs
    · exact one_le_e h0 h0'
    · exact one_le_e h1 h1'
  exact hr.jet_np _ _ he ENNReal.ofReal_ne_top

/-- **forms with symbol in the ideal**, Hölder version -/
theorem ideal_est2.{u} {I : Type} [Fintype I] [DecidableEq I] {e₀ e₁ : ℝ} (h0 : 0 < e₀) (h0' : e₀ ≤ 1) (h1 : 0 < e₁) (h1' : e₁ ≤ 1) (hs : e₀ + (Fintype.card I - 1) * e₁ = 1)
    {ρ : I → ℝ} (c : I → Cut0) {m : MvPolynomial (I × Bool) ℂ} (hm : m ∈ cirIdeal ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (f : I → smAlg Ω), (∀ i, Rp (c i) (f i)) →
      ‖(fieldTr P).tr ((fieldTr P).act f m)‖ ≤ K * ∑ i, Nn P e₀ e₁ ρ f i := by
  obtain ⟨K, hK, h⟩ := ideal_sum.{u} hm (fun s => ∏ l, Cj (c l) (s (l, false)) (s (l, true))) fun s => Finset.prod_nonneg fun _ _ => Cj_nonneg _ _ _
  refine ⟨K, hK, fun Ω _ _ _ P _ _ f hf => h (smAlg Ω) (fieldTr P) f (Nn P e₀ e₁ ρ f) (fun i s => ?_) (Nn_nonneg _ _ _ _)⟩
  refine (mean_prod_le (P := P) _ (e := ex2 e₀ e₁ i) (fun l => ?_) (ex2_sum hs i)).trans (jets_le h0 h0' h1 h1' hf i s)
  rw [ex2]; split_ifs <;> assumption
end
end Dodecagonal
