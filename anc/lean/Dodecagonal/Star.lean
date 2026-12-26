import Dodecagonal.Moments
import Dodecagonal.OneStarThm

/-! # Energy of the part of a field on one star -/

namespace Dodecagonal
open Complex Finset OneStar

/-- The star `w · D` for a unit complex number `w = e^{iθ}`. -/
noncomputable def starPts (w : ℂ) : Finset ℂ := univ.image (fun i : Fin 24 => w * Dc i)

lemma mul_Dc_injective {w : ℂ} (hw : ‖w‖ = 1) : Function.Injective (fun i : Fin 24 => w * Dc i) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  intro i j h
  exact Dc_injective (mul_left_cancel₀ hw0 h)

lemma sum_starPts {M : Type*} [AddCommMonoid M] {w : ℂ} (hw : ‖w‖ = 1) (f : ℂ → M) :
    ∑ k ∈ starPts w, f k = ∑ i, f (w * Dc i) :=
  Finset.sum_image fun _ _ _ _ h => mul_Dc_injective hw h

lemma mem_starPts {w k : ℂ} (hw : ‖w‖ = 1) : k ∈ starPts w ↔ k ∈ Kset ∧ starIdx k = w ^ 12 := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    refine ⟨?_, starIdx_mul_Dc hw i⟩
    rcases Dc_mem_K i with h | h
    · left; rw [norm_mul, hw, one_mul, h]
    · right; rw [norm_mul, hw, one_mul, h]
  · rintro ⟨h1, h2⟩
    obtain ⟨i, e⟩ := mem_star h1 hw h2
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, e.symm⟩

lemma mul_Dc_neg (w : ℂ) (i : Fin 24) : w * Dc (negI i) = -(w * Dc i) := by rw [Dc_negI]; ring

variable {a : ℂ → ℂ} {w : ℂ}

lemma M2_starPts (hw : ‖w‖ = 1) (hc : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) :
    ((M2 (starPts w) a : ℝ) : ℂ) = m2 (fun i => a (w * Dc i)) := by
  rw [M2, sum_starPts hw, m2]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_Dc_neg, hc, conj_mul_self_of_norm]; push_cast; ring

lemma M3_starPts (hw : ‖w‖ = 1) : M3 (starPts w) a = m3 (fun i => a (w * Dc i)) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  simp only [M3, sum_starPts hw, m3]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have : w * Dc i + w * Dc j + w * Dc k = 0 ↔ Dvec i + Dvec j + Dvec k = 0 := by
    rw [← toC_eq_zero, toC_add, toC_add, ← mul_add, ← mul_add, mul_eq_zero, or_iff_right hw0]; rfl
  simp only [this]

lemma M4_starPts (hw : ‖w‖ = 1) : M4 (starPts w) a = m4 (fun i => a (w * Dc i)) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  simp only [M4, sum_starPts hw, m4]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  have : w * Dc i + w * Dc j + w * Dc k + w * Dc l = 0 ↔ Dvec i + Dvec j + Dvec k + Dvec l = 0 := by
    rw [← toC_eq_zero, toC_add, toC_add, toC_add, ← mul_add, ← mul_add, ← mul_add, mul_eq_zero,
      or_iff_right hw0]; rfl
  simp only [this]

/-- The energy `E_r = r m₂ - m₃ + m₄` of a trigonometric polynomial. -/
noncomputable def energy (r : ℝ) (S : Finset ℂ) (a : ℂ → ℂ) : ℝ :=
  r * M2 S a - (M3 S a).re + (M4 S a).re

/-- The parametrization `r = 12 t - 282 t²`. -/
noncomputable def rOf (t : ℝ) : ℝ := 12 * t - 282 * t ^ 2
/-- The energy `e = t³ (96 - 3384 t)` of the dodecagonal quasicrystal of amplitude `t`. -/
noncomputable def eOf (t : ℝ) : ℝ := t ^ 3 * (96 - 3384 * t)

lemma m2_smul (c : ℝ) (b : Fin 24 → ℂ) : m2 (fun i => (c : ℂ) * b i) = (c : ℂ) ^ 2 * m2 b := by
  simp only [m2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
lemma m3_smul (c : ℝ) (b : Fin 24 → ℂ) : m3 (fun i => (c : ℂ) * b i) = (c : ℂ) ^ 3 * m3 b := by
  simp only [m3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    split_ifs <;> ring
lemma m4_smul (c : ℝ) (b : Fin 24 → ℂ) : m4 (fun i => (c : ℂ) * b i) = (c : ℂ) ^ 4 * m4 b := by
  simp only [m4, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by split_ifs <;> ring

lemma Pt_re (t : ℝ) (b : Fin 24 → ℂ) :
    Pt t b = (12 - 282 * t) * (m2 b).re - (m3 b).re + t * (m4 b).re + (3384 * t - 96) := by
  simp [Pt]

/-- Equation (5.2): `E_r(tψ) - e(r) = t³ P_t(ψ)`. -/
lemma energy_star (hw : ‖w‖ = 1) (hc : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) {t : ℝ} (ht : t ≠ 0) :
    energy (rOf t) (starPts w) a = eOf t + t ^ 3 * Pt t (fun i => ((t⁻¹ : ℝ) : ℂ) * a (w * Dc i)) := by
  have h2 : M2 (starPts w) a = (m2 (fun i => a (w * Dc i))).re := by
    rw [← M2_starPts hw hc, Complex.ofReal_re]
  rw [energy, h2, M3_starPts hw, M4_starPts hw, Pt_re, m2_smul, m3_smul, m4_smul, rOf, eOf]
  simp only [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  field_simp
  ring

lemma sym_scaled (hc : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) (t : ℝ) (i : Fin 24) :
    ((t⁻¹ : ℝ) : ℂ) * a (w * Dc (negI i)) = (starRingEnd ℂ) (((t⁻¹ : ℝ) : ℂ) * a (w * Dc i)) := by
  rw [mul_Dc_neg, hc, map_mul, Complex.conj_ofReal]

/-- One star: `E_r ≥ e(r)`. -/
theorem energy_star_ge (hw : ‖w‖ = 1) (hc : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) {t : ℝ}
    (h4 : 4 / 141 ≤ t) (h5 : t ≤ 5 / 141) : eOf t ≤ energy (rOf t) (starPts w) a := by
  have ht : 0 < t := by linarith
  rw [energy_star hw hc ht.ne']
  have := Pt_nonneg (a := fun i => ((t⁻¹ : ℝ) : ℂ) * a (w * Dc i)) (sym_scaled hc t) h4 h5
  have : 0 ≤ t ^ 3 * Pt t (fun i => ((t⁻¹ : ℝ) : ℂ) * a (w * Dc i)) := by positivity
  linarith

/-- The amplitudes on the star `w D` are those of a dodecagonal quasicrystal of amplitude `t`. -/
def IsQC (t : ℝ) (w : ℂ) (a : ℂ → ℂ) : Prop :=
  ∃ l : IV →+ Real.Angle, ∀ i, a (w * Dc i) = (t : ℂ) * ((l (Dvec i)).toCircle : ℂ)

lemma isChar_scaled {t : ℝ} (ht : t ≠ 0) :
    IsChar (fun i => ((t⁻¹ : ℝ) : ℂ) * a (w * Dc i)) ↔ IsQC t w a := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, fun i => ?_⟩
    rw [← hl i]; push_cast; field_simp
  · rintro ⟨l, hl⟩
    refine ⟨l, fun i => ?_⟩
    simp only [hl i]; push_cast; field_simp

theorem energy_star_eq_iff (hw : ‖w‖ = 1) (hc : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) {t : ℝ}
    (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) :
    energy (rOf t) (starPts w) a = eOf t ↔ IsQC t w a := by
  have ht : 0 < t := by linarith
  rw [energy_star hw hc ht.ne', add_eq_left, mul_eq_zero, or_iff_right (by positivity),
    Pt_eq_zero_iff (a := fun i => ((t⁻¹ : ℝ) : ℂ) * a (w * Dc i)) (sym_scaled hc t) h4 h5, isChar_scaled ht.ne']

lemma eOf_four : eOf (4 / 141) = 0 := by norm_num [eOf]
lemma rOf_four : rOf (4 / 141) = 16 / 141 := by norm_num [rOf]

theorem energy_star4_eq_iff (hw : ‖w‖ = 1) (hc : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) :
    energy (16 / 141) (starPts w) a = 0 ↔ (∀ i, a (w * Dc i) = 0) ∨ IsQC (4 / 141) w a := by
  have ht : (4 / 141 : ℝ) ≠ 0 := by norm_num
  have h := energy_star hw hc ht
  rw [rOf_four, eOf_four, zero_add] at h
  rw [h, mul_eq_zero, or_iff_right (by positivity), Pt4_eq_zero_iff (a := fun i => (((4 / 141 : ℝ)⁻¹ : ℝ) : ℂ) * a (w * Dc i)) (sym_scaled hc _), isChar_scaled ht]
  simp

/-- One star: `E_r ≥ -(16/141 - r) m₂`. -/
theorem energy_star_ge' (hw : ‖w‖ = 1) (hc : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) (r : ℝ) :
    -(16 / 141 - r) * M2 (starPts w) a ≤ energy r (starPts w) a := by
  have h := energy_star_ge hw hc (le_refl (4 / 141)) (by norm_num)
  rw [rOf_four, eOf_four, energy] at h
  rw [energy]; linarith

lemma energy_smul (c r : ℝ) (S : Finset ℂ) (a : ℂ → ℂ) : energy r S (fun k => (c : ℂ) * a k) =
    r * M2 S a * c ^ 2 - (M3 S a).re * c ^ 3 + (M4 S a).re * c ^ 4 := by
  have h2 : M2 S (fun k => (c : ℂ) * a k) = c ^ 2 * M2 S a := by
    simp only [M2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h3 : M3 S (fun k => (c : ℂ) * a k) = (c : ℂ) ^ 3 * M3 S a := by
    simp only [M3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      split_ifs <;> ring
  have h4 : M4 S (fun k => (c : ℂ) * a k) = (c : ℂ) ^ 4 * M4 S a := by
    simp only [M4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  rw [energy, h2, h3, h4]
  simp only [← Complex.ofReal_pow, Complex.re_ofReal_mul]; ring

/-- **Corollary 5.2**: on one star `m₃² ≤ (64/141) m₂ m₄`. -/
theorem star_m3_sq (hw : ‖w‖ = 1) (hc : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) :
    (M3 (starPts w) a).re ^ 2 ≤ 64 / 141 * M2 (starPts w) a * (M4 (starPts w) a).re := by
  have key : ∀ c : ℝ, 0 ≤ 16 / 141 * M2 (starPts w) a * c ^ 2 - (M3 (starPts w) a).re * c ^ 3
      + (M4 (starPts w) a).re * c ^ 4 := by
    intro c
    have h := energy_star_ge (a := fun k => (c : ℂ) * a k) hw
      (by intro k; rw [hc, map_mul, Complex.conj_ofReal]) (le_refl (4 / 141)) (by norm_num)
    rwa [rOf_four, eOf_four, energy_smul] at h
  generalize M2 (starPts w) a = A at *
  generalize (M3 (starPts w) a).re = B at *
  generalize (M4 (starPts w) a).re = C at *
  have key2 : ∀ c : ℝ, 0 ≤ C * (c * c) + (-B) * c + 16 / 141 * A := by
    have h1 : ∀ c : ℝ, c ≠ 0 → 0 ≤ C * (c * c) + (-B) * c + 16 / 141 * A := by
      intro c hc0
      have h2 : 0 < c ^ 2 := by positivity
      have := key c
      refine nonneg_of_mul_nonneg_right (a := c ^ 2) ?_ h2
      linarith [this]
    intro c
    by_cases hc0 : c = 0
    · subst hc0
      have hcont : Filter.Tendsto (fun c : ℝ => C * (c * c) + (-B) * c + 16 / 141 * A)
          (nhdsWithin 0 {0}ᶜ) (nhds (C * (0 * 0) + (-B) * 0 + 16 / 141 * A)) :=
        ((by fun_prop : Continuous fun c : ℝ => C * (c * c) + (-B) * c + 16 / 141 * A).tendsto 0).mono_left
          nhdsWithin_le_nhds
      exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun c hc => h1 c hc)
    · exact h1 c hc0
  have := discrim_le_zero key2
  rw [discrim] at this
  linarith

/-- Sums over the finitely many nonzero amplitudes agree with sums over the full star. -/
lemma M_extend {S S' : Finset ℂ} (hS : S ⊆ S') (h0 : ∀ k ∈ S', k ∉ S → a k = 0) :
    M2 S a = M2 S' a ∧ M3 S a = M3 S' a ∧ M4 S a = M4 S' a := by
  have key : ∀ {M : Type} [AddCommMonoid M] (f : ℂ → M), (∀ k, a k = 0 → f k = 0) →
      ∑ k ∈ S, f k = ∑ k ∈ S', f k := by
    intro M _ f hf
    exact Finset.sum_subset hS fun k hk hk' => hf k (h0 k hk hk')
  refine ⟨key _ (fun k hk => by simp [hk]), ?_, ?_⟩
  · unfold M3
    rw [key _ (fun k hk => Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => by simp [hk])]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [key _ (fun l hl => Finset.sum_eq_zero fun m _ => by simp [hl])]
    refine Finset.sum_congr rfl fun l _ => key _ (fun m hm => by simp [hm])
  · unfold M4
    rw [key _ (fun k hk => Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ =>
      Finset.sum_eq_zero fun n _ => by simp [hk])]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [key _ (fun l hl => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => by simp [hl])]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [key _ (fun m hm => Finset.sum_eq_zero fun n _ => by simp [hm])]
    exact Finset.sum_congr rfl fun m _ => key _ (fun n hn => by simp [hn])

end Dodecagonal
