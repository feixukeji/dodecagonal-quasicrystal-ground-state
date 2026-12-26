import Dodecagonal.Cubic
import Dodecagonal.Sharp

/-! # The cubic moment of a field on the two circles is the sum over stars -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

lemma incl_eig {k : ℂ} {b : Lp ℂ 4 P} : incl P b ∈ (R2 P).eig k ↔ b ∈ (R4 P).eig k := by
  constructor
  · intro h x
    apply incl_injective
    rw [← incl_equiv, h x, map_smul]
  · intro h x
    rw [incl_equiv, h x, map_smul]

lemma mul4_eig {k l : ℂ} {b c : Lp ℂ 4 P} (hb : b ∈ (R4 P).eig k) (hc : c ∈ (R4 P).eig l) :
    mul4 P b c ∈ (R2 P).eig (k + l) := by
  intro x
  rw [mul4_equiv, hb x, hc x, map_smul, map_smul, _root_.smul_apply, smul_smul, chr_add_left, map_mul,
    mul_comm]

lemma star_eig {k : ℂ} {b : Lp ℂ 4 P} (hb : b ∈ (R4 P).eig k) : star b ∈ (R4 P).eig (-k) := by
  intro x
  rw [R4_star, hb x, chr_neg_left]
  apply Lp.ext
  filter_upwards [star_coe ((starRingEnd ℂ) (chr k x) • b), Lp.coeFn_smul ((starRingEnd ℂ) (chr k x)) b,
    Lp.coeFn_smul ((starRingEnd ℂ) ((starRingEnd ℂ) (chr k x))) (star b), star_coe b] with ω h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul, map_mul]

section ergodic
variable [ErgodicVAdd ℂ Ω P]

/-- the atom of frequency `k` of an `L⁴` field, in `L⁴` -/
noncomputable def at4 (k : ℂ) (b : Lp ℂ 4 P) : Lp ℂ 4 P :=
  (eig_lift ((R2 P).atom_mem k (incl P b))).choose

lemma incl_at4 (k : ℂ) (b : Lp ℂ 4 P) : incl P (at4 k b) = (R2 P).atom k (incl P b) :=
  (eig_lift ((R2 P).atom_mem k (incl P b))).choose_spec

lemma at4_mem (k : ℂ) (b : Lp ℂ 4 P) : at4 k b ∈ (R4 P).eig k := by
  rw [← incl_eig, incl_at4]; exact Rep.atom_mem _ _ _

lemma at4_add (k : ℂ) (b c : Lp ℂ 4 P) : at4 k (b + c) = at4 k b + at4 k c := by
  apply incl_injective; rw [map_add, incl_at4, incl_at4, incl_at4, map_add, Rep.atom_add]

lemma at4_sub (k : ℂ) (b c : Lp ℂ 4 P) : at4 k (b - c) = at4 k b - at4 k c := by
  apply incl_injective; rw [map_sub, incl_at4, incl_at4, incl_at4, map_sub, Rep.atom_sub]

lemma at4_sum {ι : Type*} (k : ℂ) (S : Finset ι) (b : ι → Lp ℂ 4 P) :
    at4 k (∑ i ∈ S, b i) = ∑ i ∈ S, at4 k (b i) := by
  apply incl_injective
  rw [map_sum, incl_at4, map_sum, Rep.atom, map_sum]
  exact Finset.sum_congr rfl fun i _ => (incl_at4 k (b i)).symm

lemma at4_self {k : ℂ} {b : Lp ℂ 4 P} (hb : b ∈ (R4 P).eig k) : at4 k b = b := by
  apply incl_injective; rw [incl_at4]; exact Rep.atom_eq_self _ (incl_eig.2 hb)

lemma at4_ne {k l : ℂ} (h : k ≠ l) {b : Lp ℂ 4 P} (hb : b ∈ (R4 P).eig l) : at4 k b = 0 := by
  apply incl_injective
  rw [incl_at4, map_zero]
  exact Rep.atom_eq_of _ (Submodule.zero_mem _) fun e he => by
    rw [inner_zero_right]; exact Rep.eig_orthogonal _ h he (incl_eig.2 hb)

lemma at4_at4 (k l : ℂ) (b : Lp ℂ 4 P) : at4 k (at4 l b) = if k = l then at4 l b else 0 := by
  split_ifs with h
  · rw [h]; exact at4_self (at4_mem l b)
  · exact at4_ne h (at4_mem l b)

lemma at4_off {ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℂ} {b : Lp ℂ 4 P} (hb : (R4 P).Helm ρ b) (hk : ‖k‖ ≠ ρ) :
    at4 k b = 0 := by
  apply incl_injective
  rw [incl_at4, map_zero]
  exact Rep.helm_atom (helm_incl hb) fun h => hk ((pow_left_inj₀ (norm_nonneg k) hρ two_ne_zero).1 h)

lemma at4_helm {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℂ) {b : Lp ℂ 4 P} (hb : (R4 P).Helm ρ b) :
    (R4 P).Helm ρ (at4 k b) := by
  by_cases h : ‖k‖ = ρ
  · rw [← h]; exact Rep.eig_helm (at4_mem k b)
  · rw [at4_off hρ hb h]; exact Rep.Helm.zero

/-- removing finitely many atoms -/
lemma at4_remove (S : Finset ℂ) (k : ℂ) (b : Lp ℂ 4 P) :
    at4 k (b - ∑ l ∈ S, at4 l b) = if k ∈ S then 0 else at4 k b := by
  rw [at4_sub, at4_sum]
  simp only [at4_at4]
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

lemma at4_star (k : ℂ) (b : Lp ℂ 4 P) : at4 (-k) (star b) = star (at4 k b) := by
  apply incl_injective
  rw [incl_at4]
  refine Rep.atom_eq_of _ (incl_eig.2 (star_eig (at4_mem k b))) fun e he => ?_
  obtain ⟨g, rfl⟩ := eig_lift he
  have hg : star g ∈ (R4 P).eig k := by simpa using star_eig (incl_eig.1 he)
  have key : ∀ c : Lp ℂ 4 P, ⟪incl P g, incl P (star c)⟫_ℂ = (starRingEnd ℂ) ⟪incl P (star g), incl P c⟫_ℂ := by
    intro c
    rw [inner2, inner2, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [incl_coe g, incl_coe (star c), incl_coe (star g), incl_coe c, star_coe g, star_coe c]
      with ω h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6]; simp only [map_mul, Complex.conj_conj]
  rw [key, key, incl_at4]
  congr 1
  rw [Rep.atom, ← Submodule.inner_starProjection_left_eq_right]
  congr 1; exact ((R2 P).atom_eq_self (incl_eig.2 hg)).symm

section triple
variable {ρ₁ ρ₂ ρ₃ κ₀ σ : ℝ} {a b c : Lp ℂ 4 P}

/-- Only finitely many atoms contribute appreciably. -/
theorem corr_approx (ha : (R4 P).Helm ρ₁ a) (hb : (R4 P).Helm ρ₂ b) (hc : (R4 P).Helm ρ₃ c)
    (h2 : 0 < ρ₂) (hκ : κ₀ = (ρ₂ ^ 2 + ρ₃ ^ 2 - ρ₁ ^ 2) / 2)
    (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) (S : Finset ℂ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ k, k ∉ S → ‖incl P (at4 k b)‖ ≤ δ) :
    ‖⟪incl P a, mul4 P b c⟫_ℂ - ∑ k ∈ S, ⟪incl P a, mul4 P (at4 k b) c⟫_ℂ‖
      ≤ 2 * ‖incl P a‖ * ‖incl P c‖ * δ := by
  have h := corr_small (b := b - ∑ l ∈ S, at4 l b) ha
    (hb.sub (Rep.Helm.sum S fun k _ => at4_helm h2.le k hb)) hc h2.ne' hκ hσ hδ0 fun k => by
      rw [← incl_at4, at4_remove]
      split_ifs with hk
      · rw [map_zero, norm_zero]; exact hδ0
      · exact hδ k hk
  have e : ⟪incl P a, mul4 P (b - ∑ l ∈ S, at4 l b) c⟫_ℂ
      = ⟪incl P a, mul4 P b c⟫_ℂ - ∑ k ∈ S, ⟪incl P a, mul4 P (at4 k b) c⟫_ℂ := by
    rw [map_sub, map_sum, _root_.sub_apply, _root_.sum_apply, inner_sub_right, inner_sum]
  rwa [e] at h

lemma conj_slope : (starRingEnd ℂ) (slope ρ₂ ρ₃ κ₀ σ) = slope ρ₂ ρ₃ κ₀ (-σ) := by
  unfold slope
  simp only [map_div₀, map_add, map_neg, map_mul, conj_ofReal, conj_I, map_pow]
  push_cast; ring

/-- averages with an eigenfunction pick out an atom of the other factor -/
lemma avg_eig {k κ : ℂ} (hb : b ∈ (R4 P).eig k) (a c : Lp ℂ 4 P) :
    Tendsto (fun r : ℝ => ⟪incl P a, avgw κ b c r⟫_ℂ) atTop
      (𝓝 ⟪incl P a, mul4 P b (at4 (-((starRingEnd ℂ) κ * k)) c)⟫_ℂ) := by
  set l := -((starRingEnd ℂ) κ * k) with hl
  have e0 : ∀ z, (starRingEnd ℂ) (chr k (κ * z)) = chr l z := by
    intro z
    rw [Rep.conj_chr, chr]
    have : ⟪k, κ * z⟫_ℝ = -⟪l, z⟫_ℝ := by
      rw [hl, inner_neg_left, neg_neg]
      simp only [Complex.inner, map_mul, Complex.conj_conj]; congr 1; ring
    rw [this]; push_cast; ring_nf
  have key : ∀ z, ⟪incl P a, prodw κ b c z⟫_ℂ = ⟪mul4 P a (star b), chr l z • (R2 P).U z (incl P c)⟫_ℂ := by
    intro z
    rw [prodw, hb (κ * z), map_smul, _root_.smul_apply, inner_smul_right, inner_incl_mul, e0,
      inner_smul_right, incl_equiv]
  have e : ∀ r : ℝ, ⟪incl P a, avgw κ b c r⟫_ℂ = ⟪mul4 P a (star b), (R2 P).op (gam r) (chr l) (incl P c)⟫_ℂ := by
    intro r
    have i2 : ∫ z, ⟪mul4 P a (star b), chr l z • (R2 P).U z (incl P c)⟫_ℂ ∂(gam r)
        = ⟪mul4 P a (star b), (R2 P).op (gam r) (chr l) (incl P c)⟫_ℂ :=
      integral_inner ((R2 P).op_integrable (chr_integrable (gam r) l) (incl P c)) _
    rw [avgw, ← integral_inner (bdd_integrable (prodw_continuous _ b c) (prodw_norm _ b c)), ← i2,
      funext key]
  simp only [e]
  have h3 := (tendsto_const_nhds (x := mul4 P a (star b))).inner (𝕜 := ℂ) ((R2 P).tendsto_atom l (incl P c))
  rwa [← incl_at4, ← inner_incl_mul] at h3

/-- exact expansion when `b` is an eigenfunction -/
theorem corr_eig {k : ℂ} (ha : (R4 P).Helm ρ₁ a) (hb : b ∈ (R4 P).eig k) (hk : ‖k‖ = ρ₂)
    (hc : (R4 P).Helm ρ₃ c)
    (h2 : 0 < ρ₂) (hκ : κ₀ = (ρ₂ ^ 2 + ρ₃ ^ 2 - ρ₁ ^ 2) / 2)
    (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) :
    ⟪incl P a, mul4 P b c⟫_ℂ = ⟪incl P a, mul4 P b (at4 (slope ρ₂ ρ₃ κ₀ (-σ) * k) c)⟫_ℂ
      + ⟪incl P a, mul4 P b (at4 (slope ρ₂ ρ₃ κ₀ σ * k) c)⟫_ℂ := by
  have hb' : (R4 P).Helm ρ₂ b := by rw [← hk]; exact Rep.eig_helm hb
  have h := corr_two ha hb' hc h2.ne' hκ hσ
  have h3 := (avg_eig (κ := -slope ρ₂ ρ₃ κ₀ σ) hb a c).add (avg_eig (κ := -slope ρ₂ ρ₃ κ₀ (-σ)) hb a c)
  have := tendsto_nhds_unique h h3
  rwa [map_neg, map_neg, conj_slope, conj_slope, neg_mul, neg_neg, neg_mul, neg_neg, neg_neg] at this

lemma slope_norm (h1 : 0 ≤ ρ₁) (h2 : 0 < ρ₂) (h3 : 0 ≤ ρ₃) (hκ : κ₀ = (ρ₂ ^ 2 + ρ₃ ^ 2 - ρ₁ ^ 2) / 2)
    (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) {k : ℂ} (hk : ‖k‖ = ρ₂) :
    ‖slope ρ₂ ρ₃ κ₀ σ * k‖ = ρ₃ ∧ ‖k + slope ρ₂ ρ₃ κ₀ σ * k‖ = ρ₁ := by
  have hre : (slope ρ₂ ρ₃ κ₀ σ).re = -κ₀ / ρ₂ ^ 2 := by
    rw [slope, ← ofReal_pow, div_ofReal_re]
    simp [-ofReal_mul, -ofReal_pow, -ofReal_sub, Complex.mul_re]
  have him : (slope ρ₂ ρ₃ κ₀ σ).im = σ * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) / ρ₂ ^ 2 := by
    rw [slope, ← ofReal_pow, div_ofReal_im]
    simp [-ofReal_mul, -ofReal_pow, -ofReal_sub, Complex.mul_im]
  have hs : (σ * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2)) ^ 2 = ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2 := by
    linear_combination (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) * hσ
  have h2' := h2.ne'
  constructor
  · refine (pow_left_inj₀ (norm_nonneg _) h3 two_ne_zero).1 ?_
    rw [norm_mul, mul_pow, hk, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    field_simp
    linear_combination hs
  · refine (pow_left_inj₀ (norm_nonneg _) h1 two_ne_zero).1 ?_
    have : k + slope ρ₂ ρ₃ κ₀ σ * k = (1 + slope ρ₂ ρ₃ κ₀ σ) * k := by ring
    rw [this, norm_mul, mul_pow, hk, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im,
      one_re, one_im, hre, him]
    field_simp
    linear_combination hs - 2 * ρ₂ ^ 2 * hκ

theorem corr_eig_sum {k : ℂ} (ha : (R4 P).Helm ρ₁ a) (hb : b ∈ (R4 P).eig k) (hk : ‖k‖ = ρ₂)
    (hc : (R4 P).Helm ρ₃ c) (h1 : 0 ≤ ρ₁) (h2 : 0 < ρ₂) (h3 : 0 ≤ ρ₃)
    (hκ : κ₀ = (ρ₂ ^ 2 + ρ₃ ^ 2 - ρ₁ ^ 2) / 2)
    (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) (F : Finset ℂ)
    (hF : ∀ l, ‖l‖ = ρ₃ → ‖k + l‖ = ρ₁ → l ∈ F) :
    ⟪incl P a, mul4 P b c⟫_ℂ = ∑ l ∈ F, ⟪incl P a, mul4 P b (at4 l c)⟫_ℂ := by
  have h := corr_eig ha hb hk (hc.sub (Rep.Helm.sum F fun l _ => at4_helm h3 l hc)) h2 hκ hσ
  have hσ' : (-σ) ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1 := by rw [neg_sq]; exact hσ
  have m1 := slope_norm h1 h2 h3 hκ hσ hk
  have m2 := slope_norm h1 h2 h3 hκ hσ' hk
  rw [at4_remove, at4_remove, if_pos (hF _ m1.1 m1.2), if_pos (hF _ m2.1 m2.2), map_zero, inner_zero_right,
    add_zero, map_sub, map_sum, inner_sub_right, inner_sum] at h
  exact sub_eq_zero.1 h

end triple
end ergodic
end Dodecagonal
