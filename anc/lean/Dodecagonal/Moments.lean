import Dodecagonal.Rigid

/-!
# Moments of trigonometric polynomials

`φ(x) = ∑_{k ∈ S} a_k e^{i k·x}`, with spatial averages `E φ² = M2`, `E φ³ = M3`, `E φ⁴ = M4` given by
the zero-sum tuples of wave vectors.
-/

namespace Dodecagonal
open Complex Finset

/-- `E φ² = ∑ |a_k|²`. -/
noncomputable def M2 (S : Finset ℂ) (a : ℂ → ℂ) : ℝ := ∑ k ∈ S, ‖a k‖ ^ 2

/-- `E φ³`, the sum over zero-sum triples. -/
noncomputable def M3 (S : Finset ℂ) (a : ℂ → ℂ) : ℂ :=
  ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, if k + l + m = 0 then a k * a l * a m else 0

/-- `E φ⁴`, the sum over zero-sum quadruples. -/
noncomputable def M4 (S : Finset ℂ) (a : ℂ → ℂ) : ℂ :=
  ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, if k + l + m + n = 0 then a k * a l * a m * a n else 0

/-- The data of a real trigonometric polynomial with wave vectors on the two circles:
`S = -S ⊆ K` and `a_{-k} = conj a_k`. -/
structure IsTrig (S : Finset ℂ) (a : ℂ → ℂ) : Prop where
  neg_mem : ∀ k ∈ S, -k ∈ S
  conj : ∀ k, a (-k) = (starRingEnd ℂ) (a k)

lemma M2_nonneg (S : Finset ℂ) (a : ℂ → ℂ) : 0 ≤ M2 S a := Finset.sum_nonneg fun _ _ => by positivity

/-- The part of the spectrum on the star with index `u`. -/
noncomputable def onStar (S : Finset ℂ) (u : ℂ) : Finset ℂ := S.filter (fun k => starIdx k = u)

/-- The indices of the stars met by `S`. -/
noncomputable def stars (S : Finset ℂ) : Finset ℂ := S.image starIdx

lemma mem_onStar {S : Finset ℂ} {u k : ℂ} : k ∈ onStar S u ↔ k ∈ S ∧ starIdx k = u := by
  simp [onStar]

lemma sum_onStar {M : Type*} [AddCommMonoid M] (S : Finset ℂ) (f : ℂ → M) :
    ∑ u ∈ stars S, ∑ k ∈ onStar S u, f k = ∑ k ∈ S, f k :=
  Finset.sum_fiberwise_of_maps_to (fun _ hk => Finset.mem_image_of_mem _ hk) f

lemma M2_stars (S : Finset ℂ) (a : ℂ → ℂ) : ∑ u ∈ stars S, M2 (onStar S u) a = M2 S a :=
  sum_onStar S _

lemma sum_filter_star {S : Finset ℂ} {u : ℂ} (f : ℂ → ℂ) :
    ∑ k ∈ onStar S u, f k = ∑ k ∈ S, if starIdx k = u then f k else 0 := Finset.sum_filter _ _

lemma IsTrig.onStar {S : Finset ℂ} {a : ℂ → ℂ} (h : IsTrig S a) (u : ℂ) : IsTrig (onStar S u) a := by
  refine ⟨fun k hk => ?_, h.conj⟩
  rw [mem_onStar] at *
  exact ⟨h.neg_mem k hk.1, by rw [starIdx_neg]; exact hk.2⟩

/-- **Lemma 3.2(a)** for trigonometric polynomials: the cubic moment splits over stars. -/
theorem M3_stars {S : Finset ℂ} (hK : ∀ k ∈ S, k ∈ Kset) (a : ℂ → ℂ) :
    M3 S a = ∑ u ∈ stars S, M3 (onStar S u) a := by
  classical
  have h1 : ∀ u ∈ stars S, M3 (onStar S u) a = ∑ k ∈ onStar S u, ∑ l ∈ S, ∑ m ∈ S,
      if k + l + m = 0 then a k * a l * a m else 0 := by
    intro u _
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_onStar] at hk
    rw [sum_filter_star]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [sum_filter_star]
    by_cases h : starIdx l = u
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun m hm => ?_
      by_cases h0 : k + l + m = 0
      · obtain ⟨-, h2⟩ := rigid_ii (hK k hk.1) (hK l hl) (hK m hm) h0
        rw [if_pos (h2.trans hk.2)]
      · simp [h0]
    · rw [if_neg h, eq_comm]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [if_neg]
      intro h0
      obtain ⟨h2, -⟩ := rigid_ii (hK k hk.1) (hK l hl) (hK m hm) h0
      exact h (h2.trans hk.2)
  rw [Finset.sum_congr rfl h1, sum_onStar S (fun k => ∑ l ∈ S, ∑ m ∈ S,
      if k + l + m = 0 then a k * a l * a m else 0)]
  rfl

/-- Pairs in one star. -/
lemma M2_sq_stars (S : Finset ℂ) (a : ℂ → ℂ) :
    M2 S a ^ 2 - ∑ u ∈ stars S, M2 (onStar S u) a ^ 2 =
      ∑ k ∈ S, ∑ l ∈ S, if starIdx l ≠ starIdx k then ‖a k‖ ^ 2 * ‖a l‖ ^ 2 else 0 := by
  classical
  have h1 : ∀ u ∈ stars S, M2 (onStar S u) a ^ 2 = ∑ k ∈ onStar S u, ∑ l ∈ S,
      if starIdx l = starIdx k then ‖a k‖ ^ 2 * ‖a l‖ ^ 2 else 0 := by
    intro u _
    rw [pow_two, M2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_onStar] at hk
    rw [hk.2, onStar, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, sum_onStar S (fun k => ∑ l ∈ S,
      if starIdx l = starIdx k then ‖a k‖ ^ 2 * ‖a l‖ ^ 2 else 0), pow_two, M2, Finset.sum_mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : starIdx l = starIdx k <;> simp [h]

open Classical in
/-- Quadruples in one star. -/
lemma M4_sub_stars (S : Finset ℂ) (a : ℂ → ℂ) :
    M4 S a - ∑ u ∈ stars S, M4 (onStar S u) a =
      ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S,
        if k + l + m + n = 0 ∧ ¬ (starIdx l = starIdx k ∧ starIdx m = starIdx k ∧ starIdx n = starIdx k)
          then a k * a l * a m * a n else 0 := by
  have h1 : ∀ u ∈ stars S, M4 (onStar S u) a = ∑ k ∈ onStar S u, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S,
      if k + l + m + n = 0 ∧ (starIdx l = starIdx k ∧ starIdx m = starIdx k ∧ starIdx n = starIdx k)
        then a k * a l * a m * a n else 0 := by
    intro u _
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_onStar] at hk
    rw [sum_filter_star, hk.2]
    refine Finset.sum_congr rfl fun l hl => ?_
    by_cases h : starIdx l = u
    · rw [if_pos h, sum_filter_star]
      refine Finset.sum_congr rfl fun m hm => ?_
      by_cases h' : starIdx m = u
      · rw [if_pos h', sum_filter_star]
        refine Finset.sum_congr rfl fun n hn => ?_
        by_cases h'' : starIdx n = u <;> simp [h, h', h'']
      · rw [if_neg h', eq_comm]
        exact Finset.sum_eq_zero fun n _ => by simp [h']
    · rw [if_neg h, eq_comm]
      exact Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => by simp [h]
  rw [Finset.sum_congr rfl h1, sum_onStar S (fun k => ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S,
      if k + l + m + n = 0 ∧ (starIdx l = starIdx k ∧ starIdx m = starIdx k ∧ starIdx n = starIdx k)
        then a k * a l * a m * a n else 0), M4]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => ?_
  by_cases h0 : k + l + m + n = 0 <;>
    by_cases h : (starIdx l = starIdx k ∧ starIdx m = starIdx k ∧ starIdx n = starIdx k) <;> simp [h0, h]

end Dodecagonal
