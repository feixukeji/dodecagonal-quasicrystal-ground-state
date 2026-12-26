import Dodecagonal.Star
import Dodecagonal.Between
import Dodecagonal.Scalar

/-!
# Section 6: from stars to the energy bound

The statements are formulated for amplitude functions `a : ℂ → ℂ` whose masses on the stars are
summable; they are applied to trigonometric polynomials here and to general fields later.
-/

namespace Dodecagonal
open Complex Finset

/-- Indices of stars: the unit circle, `u = e^{12 iθ}`. -/
abbrev StarI : Type := {u : ℂ // ‖u‖ = 1}

lemma exists_root (u : StarI) : ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ 12 = u.1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) u.1 (n := 12) (by norm_num)
  refine ⟨w, ?_, hw⟩
  have : ‖w‖ ^ 12 = 1 := by rw [← norm_pow, hw, u.2]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this

/-- A direction `w = e^{iθ}` of the star with index `u`. -/
noncomputable def dir (u : StarI) : ℂ := (exists_root u).choose
lemma norm_dir (u : StarI) : ‖dir u‖ = 1 := (exists_root u).choose_spec.1
lemma dir_pow (u : StarI) : dir u ^ 12 = u.1 := (exists_root u).choose_spec.2

/-- The star with index `u`, a set of 24 vectors. -/
noncomputable def starSet (u : StarI) : Finset ℂ := starPts (dir u)

lemma mem_starSet {u : StarI} {k : ℂ} : k ∈ starSet u ↔ k ∈ Kset ∧ starIdx k = u.1 := by
  rw [starSet, mem_starPts (norm_dir u), dir_pow]

lemma norm_starIdx {k : ℂ} (h : k ∈ Kset) : ‖starIdx k‖ = 1 := by
  obtain ⟨u, hu, e⟩ := exists_star h
  rw [e, norm_pow, hu, one_pow]

variable {a : ℂ → ℂ}

lemma M2_eq_zero {S : Finset ℂ} (h : M2 S a = 0) : ∀ k ∈ S, a k = 0 := by
  intro k hk
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).1 h k hk
  simpa using this

lemma M4_star_nonneg {w : ℂ} (hw : ‖w‖ = 1) (hc : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) :
    0 ≤ (M4 (starPts w) a).re := by
  have h := star_m3_sq hw hc
  have hn := M2_nonneg (starPts w) a
  by_cases h0 : M2 (starPts w) a = 0
  · have := M2_eq_zero h0
    have e : M4 (starPts w) a = 0 := by
      unfold M4
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ =>
        Finset.sum_eq_zero fun n _ => ?_
      simp [this k hk]
    rw [e]; simp
  · generalize M2 (starPts w) a = A at *
    generalize (M4 (starPts w) a).re = C at *
    have h1 := (sq_nonneg _).trans h
    exact nonneg_of_mul_nonneg_right h1 (by positivity)

lemma energy_star_zero {r : ℝ} {S : Finset ℂ} (h : M2 S a = 0) : energy r S a = 0 := by
  have h0 := M2_eq_zero h
  have e3 : M3 S a = 0 := Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ =>
    Finset.sum_eq_zero fun m _ => by simp [h0 k hk]
  have e4 : M4 S a = 0 := Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ =>
    Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => by simp [h0 k hk]
  simp [energy, h, e3, e4]

/-- The hypotheses under which Section 6 is carried out: `m₂, m₃, m₄` are the moments of a field with
star amplitudes `a`; the cubic moment splits over stars, and the quartic moment satisfies the
inequality between stars. -/
structure StarBound (a : ℂ → ℂ) (m₂ m₃ m₄ : ℝ) : Prop where
  conj : ∀ k, a (-k) = (starRingEnd ℂ) (a k)
  sum2 : Summable fun u : StarI => M2 (starSet u) a
  le2 : ∑' u : StarI, M2 (starSet u) a ≤ m₂
  sum3 : HasSum (fun u : StarI => (M3 (starSet u) a).re) m₃
  le4 : ∀ T : Finset StarI, ∑ u ∈ T, (M4 (starSet u) a).re + 17 / 20 *
    ((∑' u : StarI, M2 (starSet u) a) ^ 2 - ∑' u : StarI, M2 (starSet u) a ^ 2) ≤ m₄

namespace StarBound
variable {m₂ m₃ m₄ : ℝ} (h : StarBound a m₂ m₃ m₄)
include h

lemma sum4 : Summable fun u : StarI => (M4 (starSet u) a).re :=
  summable_of_sum_le (fun u => M4_star_nonneg (norm_dir u) h.conj) (c := m₄ - 17 / 20 *
    ((∑' u : StarI, M2 (starSet u) a) ^ 2 - ∑' u : StarI, M2 (starSet u) a ^ 2))
    fun T => by linarith [h.le4 T]

lemma sumE (r : ℝ) : Summable fun u : StarI => energy r (starSet u) a :=
  ((h.sum2.mul_left r).sub h.sum3.summable).add h.sum4

/-- Equation (6.1). -/
lemma le_energy (r : ℝ) : ∑' u : StarI, energy r (starSet u) a + r * (m₂ - ∑' u : StarI, M2 (starSet u) a)
    + 17 / 20 * ((∑' u : StarI, M2 (starSet u) a) ^ 2 - ∑' u : StarI, M2 (starSet u) a ^ 2)
    ≤ r * m₂ - m₃ + m₄ := by
  have e : ∑' u : StarI, energy r (starSet u) a = r * ∑' u : StarI, M2 (starSet u) a - m₃
      + ∑' u : StarI, (M4 (starSet u) a).re := by
    unfold energy
    rw [((h.sum2.mul_left r).sub h.sum3.summable).tsum_add h.sum4,
      (h.sum2.mul_left r).tsum_sub h.sum3.summable, tsum_mul_left, h.sum3.tsum_eq]
  have h4 : ∑' u : StarI, (M4 (starSet u) a).re ≤ m₄ - 17 / 20 *
      ((∑' u : StarI, M2 (starSet u) a) ^ 2 - ∑' u : StarI, M2 (starSet u) a ^ 2) :=
    h.sum4.tsum_le_of_sum_le fun T => by linarith [h.le4 T]
  rw [e]; linarith

/-- **Section 6, part (a)**: `E_r ≥ e(r)` for `10/141 ≤ r < 16/141`; equality forces a single star
carrying the amplitudes of a dodecagonal quasicrystal. -/
theorem case_a {t : ℝ} (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) :
    eOf t ≤ rOf t * m₂ - m₃ + m₄ ∧ (rOf t * m₂ - m₃ + m₄ = eOf t →
      m₂ = ∑' u : StarI, M2 (starSet u) a ∧
      ∃ u₀ : StarI, (∀ u, u ≠ u₀ → M2 (starSet u) a = 0) ∧ IsQC t (dir u₀) a) := by
  have hr : 0 < rOf t := by unfold rOf; nlinarith
  have hδ : 0 < 16 / 141 - rOf t := by
    have : 16 / 141 - rOf t = (t - 4 / 141) * (282 * t - 4) := by unfold rOf; ring
    rw [this]; apply mul_pos <;> linarith
  have he : eOf t < 0 := by
    unfold eOf; apply mul_neg_of_pos_of_neg (by positivity); linarith
  have hk := Scalar.key_ineq h4 h5
  have key := Scalar.case_a (M := fun u : StarI => M2 (starSet u) a)
    (E := fun u : StarI => energy (rOf t) (starSet u) a) (fun u => M2_nonneg _ _) h.sum2 hδ
    (κ := 17 / 20) (by norm_num) he (h.sumE _)
    (fun u => energy_star_ge (norm_dir u) h.conj h4.le h5)
    (fun u => energy_star_ge' (norm_dir u) h.conj _) (by unfold rOf eOf; exact hk)
  have h1 := h.le_energy (rOf t)
  have h2 := h.le2
  have h3 : 0 ≤ rOf t * (m₂ - ∑' u : StarI, M2 (starSet u) a) := mul_nonneg hr.le (by linarith)
  refine ⟨by linarith [key.1], fun heq => ?_⟩
  have h6 : rOf t * (m₂ - ∑' u : StarI, M2 (starSet u) a) = 0 := by linarith [key.1]
  refine ⟨by linarith [(mul_eq_zero.1 h6).resolve_left hr.ne'], ?_⟩
  obtain ⟨u₀, e1, e2⟩ := key.2 (by linarith [key.1])
  exact ⟨u₀, e1, (energy_star_eq_iff (norm_dir u₀) h.conj h4 h5).1 e2⟩

/-- **Section 6, part (b)**: `E_r ≥ 0` at `r = 16/141`. -/
theorem case_b : 0 ≤ 16 / 141 * m₂ - m₃ + m₄ ∧ (16 / 141 * m₂ - m₃ + m₄ = 0 →
      m₂ = 0 ∨ (m₂ = ∑' u : StarI, M2 (starSet u) a ∧
      ∃ u₀ : StarI, (∀ u, u ≠ u₀ → M2 (starSet u) a = 0) ∧ IsQC (4 / 141) (dir u₀) a)) := by
  have hE : ∀ u : StarI, 0 ≤ energy (16 / 141) (starSet u) a := fun u => by
    have := energy_star_ge (norm_dir u) h.conj (le_refl (4 / 141)) (by norm_num)
    rwa [rOf_four, eOf_four] at this
  have key := Scalar.case_b (M := fun u : StarI => M2 (starSet u) a)
    (E := fun u : StarI => energy (16 / 141) (starSet u) a) (fun u => M2_nonneg _ _) h.sum2
    (κ := 17 / 20) (by norm_num) (h.sumE _) hE
  have h1 := h.le_energy (16 / 141)
  have h2 := h.le2
  have h3 : 0 ≤ (16 / 141 : ℝ) * (m₂ - ∑' u : StarI, M2 (starSet u) a) := by
    apply mul_nonneg (by norm_num); linarith
  refine ⟨by linarith [key.1], fun heq => ?_⟩
  have h6 : m₂ = ∑' u : StarI, M2 (starSet u) a := by linarith [key.1]
  obtain ⟨k1, k2⟩ := key.2 (by linarith [key.1])
  rcases k2 with k2 | ⟨u₀, k2⟩
  · left; rw [h6]; simp [k2]
  · rcases (energy_star4_eq_iff (norm_dir u₀) h.conj).1 (k1 u₀) with k3 | k3
    · left
      have hz : (fun u : StarI => M2 (starSet u) a) = fun _ => 0 := by
        funext u
        by_cases hu : u = u₀
        · subst hu
          show M2 (starPts (dir u)) a = 0
          rw [M2, sum_starPts (norm_dir u)]; simp [k3]
        · exact k2 u hu
      rw [h6, hz, tsum_zero]
    · right; exact ⟨h6, u₀, k2, k3⟩

/-- **Section 6, part (c)**: `E_r ≥ (r - 16/141) m₂`. -/
theorem case_c (r : ℝ) : (r - 16 / 141) * m₂ ≤ r * m₂ - m₃ + m₄ := by
  linarith [h.case_b.1]

end StarBound

/-! ### Trigonometric polynomials -/

section trig
variable {S : Finset ℂ}

lemma onStar_extend (hK : ∀ k ∈ S, k ∈ Kset) (h0 : ∀ k, k ∉ S → a k = 0) (u : StarI) :
    M2 (onStar S u.1) a = M2 (starSet u) a ∧ M3 (onStar S u.1) a = M3 (starSet u) a ∧
      M4 (onStar S u.1) a = M4 (starSet u) a := by
  apply M_extend
  · intro k hk; rw [mem_onStar] at hk; exact mem_starSet.2 ⟨hK k hk.1, hk.2⟩
  · intro k hk hk'
    apply h0; intro hS; exact hk' (mem_onStar.2 ⟨hS, (mem_starSet.1 hk).2⟩)

/-- The stars met by `S`, as a finite set of indices. -/
noncomputable def starsI (S : Finset ℂ) : Finset StarI := (stars S).subtype (fun u => ‖u‖ = 1)

lemma sum_starsI (hK : ∀ k ∈ S, k ∈ Kset) {M : Type*} [AddCommMonoid M] (f : ℂ → M) :
    ∑ u ∈ starsI S, f u.1 = ∑ u ∈ stars S, f u := by
  rw [starsI, Finset.sum_subtype_eq_sum_filter]
  congr 1
  rw [Finset.filter_eq_self]
  intro u hu
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
  exact norm_starIdx (hK k hk)

lemma onStar_empty {u : StarI} (hu : u ∉ starsI S) : onStar S u.1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [mem_onStar] at hk
  apply hu
  rw [starsI, Finset.mem_subtype]
  exact Finset.mem_image.2 ⟨k, hk⟩

/-- Trigonometric polynomials satisfy the hypotheses of Section 6. -/
theorem trig_starBound (hK : ∀ k ∈ S, k ∈ Kset) (h : IsTrig S a) (h0 : ∀ k, k ∉ S → a k = 0) :
    StarBound a (M2 S a) (M3 S a).re (M4 S a).re := by
  have e2 : ∀ u : StarI, M2 (starSet u) a = M2 (onStar S u.1) a := fun u => (onStar_extend hK h0 u).1.symm
  have e3 : ∀ u : StarI, M3 (starSet u) a = M3 (onStar S u.1) a := fun u => (onStar_extend hK h0 u).2.1.symm
  have e4 : ∀ u : StarI, M4 (starSet u) a = M4 (onStar S u.1) a := fun u => (onStar_extend hK h0 u).2.2.symm
  have z2 : ∀ u : StarI, u ∉ starsI S → M2 (starSet u) a = 0 := fun u hu => by
    rw [e2, onStar_empty hu]; simp [M2]
  have z3 : ∀ u : StarI, u ∉ starsI S → (M3 (starSet u) a).re = 0 := fun u hu => by
    rw [e3, onStar_empty hu]; simp [M3]
  have t2 : ∑' u : StarI, M2 (starSet u) a = M2 S a := by
    rw [tsum_eq_sum z2]
    simp only [e2]
    rw [sum_starsI hK (fun u => M2 (onStar S u) a), M2_stars]
  have t22 : ∑' u : StarI, M2 (starSet u) a ^ 2 = ∑ u ∈ stars S, M2 (onStar S u) a ^ 2 := by
    rw [tsum_eq_sum (s := starsI S) (fun u hu => by rw [z2 u hu]; simp)]
    simp only [e2]
    exact sum_starsI hK (fun u => M2 (onStar S u) a ^ 2)
  refine ⟨h.conj, summable_of_ne_finset_zero (s := starsI S) (fun u hu => z2 u hu), t2.le, ?_, ?_⟩
  · have : HasSum (fun u : StarI => (M3 (starSet u) a).re) (∑ u ∈ starsI S, (M3 (starSet u) a).re) :=
      hasSum_sum_of_ne_finset_zero (fun u hu => z3 u hu)
    convert this using 1
    simp only [e3]
    rw [sum_starsI hK (fun u => (M3 (onStar S u) a).re), M3_stars hK, Complex.re_sum]
  · intro T
    have hb := between_stars hK h
    rw [t2, t22]
    have : ∑ u ∈ T, (M4 (starSet u) a).re ≤ ∑ u ∈ starsI S, (M4 (starSet u) a).re := by
      classical
      calc ∑ u ∈ T, (M4 (starSet u) a).re ≤ ∑ u ∈ T ∪ starsI S, (M4 (starSet u) a).re :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              fun u _ _ => M4_star_nonneg (norm_dir u) h.conj
        _ = _ := (Finset.sum_subset Finset.subset_union_right fun u _ hu => by
            rw [e4, onStar_empty hu]; simp [M4]).symm
    simp only [e4] at this ⊢
    rw [sum_starsI hK (fun u => (M4 (onStar S u) a).re)] at this
    linarith

/-- **Theorem 1.1 for trigonometric polynomials**, lower bound:
`E_r(φ) ≥ e(r)` for `r = 12t - 282t² ∈ [10/141, 16/141)`. -/
theorem trig_energy_ge (hK : ∀ k ∈ S, k ∈ Kset) (h : IsTrig S a) (h0 : ∀ k, k ∉ S → a k = 0) {t : ℝ}
    (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) : eOf t ≤ energy (rOf t) S a :=
  ((trig_starBound hK h h0).case_a h4 h5).1

end trig

end Dodecagonal
