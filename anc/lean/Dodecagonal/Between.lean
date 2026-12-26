import Dodecagonal.Moments
import Dodecagonal.BetweenPoint2
import Dodecagonal.BetweenPos

/-! # Theorem 4.1 (the inequality between stars) for trigonometric polynomials -/

namespace Dodecagonal
open Complex Finset Between

/-- Four-fold sums over `S`. -/
noncomputable def sum4 (S : Finset ℂ) (F : ℂ → ℂ → ℂ → ℂ → ℂ) : ℂ :=
  ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, F k l m n

section sums
variable {S : Finset ℂ}

lemma sum4_congr {F G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (h : ∀ k ∈ S, ∀ l ∈ S, ∀ m ∈ S, ∀ n ∈ S, F k l m n = G k l m n) : sum4 S F = sum4 S G :=
  Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun m hm =>
    Finset.sum_congr rfl fun n hn => h k hk l hl m hm n hn

lemma sum4_add (F G : ℂ → ℂ → ℂ → ℂ → ℂ) :
    sum4 S (fun k l m n => F k l m n + G k l m n) = sum4 S F + sum4 S G := by
  simp only [sum4, Finset.sum_add_distrib]

lemma sum4_swap23 (F : ℂ → ℂ → ℂ → ℂ → ℂ) : sum4 S (fun k l m n => F k m l n) = sum4 S F := by
  unfold sum4
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_comm

lemma sum4_swap34 (F : ℂ → ℂ → ℂ → ℂ → ℂ) : sum4 S (fun k l m n => F k l n m) = sum4 S F := by
  unfold sum4
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact Finset.sum_comm

lemma sum4_neg34 (hS : ∀ k ∈ S, -k ∈ S) (F : ℂ → ℂ → ℂ → ℂ → ℂ) :
    sum4 S (fun k l m n => F k l (-m) (-n)) = sum4 S F := by
  have h : ∀ f : ℂ → ℂ, ∑ m ∈ S, f (-m) = ∑ m ∈ S, f m := by
    intro f
    refine Finset.sum_nbij' (fun m => -m) (fun m => -m) hS hS ?_ ?_ ?_ <;> simp
  unfold sum4
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h (fun m => ∑ n ∈ S, F k l m (-n))]
  exact Finset.sum_congr rfl fun m _ => h _

lemma sum4_re (F : ℂ → ℂ → ℂ → ℂ → ℂ) :
    (sum4 S F).re = ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, (F k l m n).re := by
  simp only [sum4, Complex.re_sum]
end sums

variable {S : Finset ℂ} {a : ℂ → ℂ}

/-- The amplitude product restricted to zero-sum quadruples. -/
noncomputable def amp (a : ℂ → ℂ) (k l m n : ℂ) : ℂ :=
  if k + l + m + n = 0 then a k * a l * a m * a n else 0

/-- The first step of Proposition 4.2: the weighted sum is nonnegative. -/
theorem weighted_nonneg (h : IsTrig S a) :
    0 ≤ (sum4 S (fun k l m n => (vv k l m n : ℂ) * amp a k l m n)).re := by
  classical
  rw [← sum4_neg34 h.neg_mem]
  set P := S ×ˢ S with hP
  set z : ℂ × ℂ → ℂ := fun p => a p.1 * a p.2 with hz
  have e1 : sum4 S (fun k l m n => (vv k l (-m) (-n) : ℂ) * amp a k l (-m) (-n)) =
      ∑ p ∈ P, ∑ p' ∈ P, if p'.1 + p'.2 = p.1 + p.2 then
        (vv p.1 p.2 (-p'.1) (-p'.2) : ℂ) * (z p * (starRingEnd ℂ) (z p')) else 0 := by
    rw [hP, Finset.sum_product]
    unfold sum4
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    have : k + l + -m + -n = 0 ↔ m + n = k + l :=
      ⟨fun e => by linear_combination -e, fun e => by linear_combination -e⟩
    simp only [amp, this, hz, h.conj, map_mul]
    split_ifs <;> ring
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (s := P) (t := P.image (fun p => p.1 + p.2))
    (g := fun p => p.1 + p.2) (fun p hp => Finset.mem_image_of_mem _ hp), Complex.re_sum]
  refine Finset.sum_nonneg fun s _ => ?_
  have e2 : ∑ p ∈ P with p.1 + p.2 = s, ∑ p' ∈ P, (if p'.1 + p'.2 = p.1 + p.2 then
        (vv p.1 p.2 (-p'.1) (-p'.2) : ℂ) * (z p * (starRingEnd ℂ) (z p')) else 0) =
      ∑ p ∈ P with p.1 + p.2 = s, ∑ p' ∈ P with p'.1 + p'.2 = s,
        (vv p.1 p.2 (-p'.1) (-p'.2) : ℂ) * (z p * (starRingEnd ℂ) (z p')) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_filter, (Finset.mem_filter.1 hp).2]
  rw [e2]
  by_cases hs : s = 0
  · subst hs
    rw [Finset.sum_eq_zero]
    · simp
    · intro p hp
      refine Finset.sum_eq_zero fun p' _ => ?_
      simp [vv, (Finset.mem_filter.1 hp).2]
  · apply psd_local hs
    · intro p hp; exact (Finset.mem_filter.1 hp).2
    · intro p hp
      rw [Finset.mem_filter, hP, Finset.mem_product] at *
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [← hp.2]; simp [add_comm]⟩
    · intro p; simp [hz, mul_comm]

/-- The second step: symmetrization over the three splittings. -/
theorem symmetrize : sum4 S (fun k l m n => (VV k l m n : ℂ) * amp a k l m n) =
    3 * sum4 S (fun k l m n => (vv k l m n : ℂ) * amp a k l m n) := by
  have h1 : sum4 S (fun k l m n => (vv k m l n : ℂ) * amp a k l m n) =
      sum4 S (fun k l m n => (vv k l m n : ℂ) * amp a k l m n) := by
    rw [← sum4_swap23 (fun k l m n => (vv k l m n : ℂ) * amp a k l m n)]
    refine sum4_congr fun k _ l _ m _ n _ => ?_
    simp only [amp, show k + m + l + n = k + l + m + n by ring]
    split_ifs <;> ring
  have h2 : sum4 S (fun k l m n => (vv k n l m : ℂ) * amp a k l m n) =
      sum4 S (fun k l m n => (vv k l m n : ℂ) * amp a k l m n) := by
    rw [← h1, ← sum4_swap34]
    refine sum4_congr fun k _ l _ m _ n _ => ?_
    simp only [amp, show k + l + n + m = k + l + m + n by ring]
    split_ifs <;> ring
  have e : sum4 S (fun k l m n => (VV k l m n : ℂ) * amp a k l m n) =
      sum4 S (fun k l m n => (vv k l m n : ℂ) * amp a k l m n) +
      sum4 S (fun k l m n => (vv k m l n : ℂ) * amp a k l m n) +
      sum4 S (fun k l m n => (vv k n l m : ℂ) * amp a k l m n) := by
    rw [← sum4_add, ← sum4_add]
    refine sum4_congr fun k _ l _ m _ n _ => ?_
    unfold VV; push_cast; ring
  rw [e, h1, h2]; ring

open Classical in
/-- The indicator of the quadruples `(k, -k, m, -m)` with `k, m` in different stars, weighted. -/
noncomputable def oppW (a : ℂ → ℂ) (k l m n : ℂ) : ℝ :=
  if l = -k ∧ n = -m ∧ starIdx m ≠ starIdx k then ‖a k‖ ^ 2 * ‖a m‖ ^ 2 else 0

open Classical in
noncomputable def offAmp (a : ℂ → ℂ) (k l m n : ℂ) : ℂ :=
  if k + l + m + n = 0 ∧ ¬ (starIdx l = starIdx k ∧ starIdx m = starIdx k ∧ starIdx n = starIdx k)
    then a k * a l * a m * a n else 0

lemma opp_case (hc : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) {k m : ℂ} (hk : k ∈ Kset) (hm : m ∈ Kset)
    (hs : starIdx m ≠ starIdx k) (V : ℝ) (hV : V = vv k m (-k) (-m) + vv k (-m) (-k) m) (F : ℂ)
    (hF : F = a k * a (-k) * (a m * a (-m))) :
    17 / 60 * (‖a k‖ ^ 2 * ‖a m‖ ^ 2) ≤ (F - 1 / 3 * ((V : ℂ) * F)).re := by
  have h1 : k + m ≠ 0 := by
    intro h0; apply hs
    rw [show m = -k by linear_combination h0, starIdx_neg]
  have h2 : k + -m ≠ 0 := by
    intro h0; apply hs
    rw [show m = k by linear_combination -h0]
  have h3 := vv_opp_add hk hm h1 h2
  rw [← hV] at h3
  have e : ∀ k, a k * a (-k) = ((‖a k‖ ^ 2 : ℝ) : ℂ) := by
    intro k; rw [hc, mul_comm]; exact conj_mul_self_of_norm
  rw [hF, e, e, show (((‖a k‖ ^ 2 : ℝ) : ℂ) * ((‖a m‖ ^ 2 : ℝ) : ℂ) -
      1 / 3 * ((V : ℂ) * (((‖a k‖ ^ 2 : ℝ) : ℂ) * ((‖a m‖ ^ 2 : ℝ) : ℂ))))
      = (((1 - V / 3) * (‖a k‖ ^ 2 * ‖a m‖ ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

/-- The third step: the pointwise bound. -/
lemma pointwise (hc : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) {k l m n : ℂ} (hk : k ∈ Kset) (hl : l ∈ Kset)
    (hm : m ∈ Kset) (hn : n ∈ Kset) :
    17 / 60 * (oppW a k l m n + oppW a k m l n + oppW a k n l m) ≤
      (offAmp a k l m n - 1 / 3 * ((VV k l m n : ℂ) * amp a k l m n)).re := by
  classical
  by_cases h0 : k + l + m + n = 0
  swap
  · have e1 : oppW a k l m n = 0 := if_neg (by rintro ⟨rfl, rfl, -⟩; exact h0 (by ring))
    have e2 : oppW a k m l n = 0 := if_neg (by rintro ⟨rfl, rfl, -⟩; exact h0 (by ring))
    have e3 : oppW a k n l m = 0 := if_neg (by rintro ⟨rfl, rfl, -⟩; exact h0 (by ring))
    simp [e1, e2, e3, amp, offAmp, h0]
  by_cases hst : (starIdx l = starIdx k ∧ starIdx m = starIdx k ∧ starIdx n = starIdx k)
  · have e1 : oppW a k l m n = 0 := if_neg (by rintro ⟨-, -, h⟩; exact h hst.2.1)
    have e2 : oppW a k m l n = 0 := if_neg (by rintro ⟨-, -, h⟩; exact h hst.1)
    have e3 : oppW a k n l m = 0 := if_neg (by rintro ⟨-, -, h⟩; exact h hst.1)
    rw [VV_star hk hl hm hn hst.1 hst.2.1 hst.2.2]
    simp [e1, e2, e3, offAmp, hst]
  have eA : amp a k l m n = a k * a l * a m * a n := if_pos h0
  have eO : offAmp a k l m n = a k * a l * a m * a n := if_pos ⟨h0, hst⟩
  rw [eA, eO]
  by_cases h2 : k + l = 0
  · have el : l = -k := by linear_combination h2
    have en : n = -m := by linear_combination h0 - h2
    subst el en
    have hs : starIdx m ≠ starIdx k := by
      intro h; apply hst; rw [starIdx_neg, starIdx_neg]; exact ⟨rfl, h, h⟩
    have e1 : oppW a k (-k) m (-m) = ‖a k‖ ^ 2 * ‖a m‖ ^ 2 := if_pos ⟨rfl, rfl, hs⟩
    have e2 : oppW a k m (-k) (-m) = 0 := if_neg (by rintro ⟨-, -, h⟩; exact h starIdx_neg)
    have e3 : oppW a k (-m) (-k) m = 0 := if_neg (by rintro ⟨-, -, h⟩; exact h starIdx_neg)
    rw [e1, e2, e3, add_zero, add_zero]
    refine opp_case hc hk hm hs _ ?_ _ (by ring)
    rw [VV, vv, if_pos (by ring)]; ring
  by_cases h3 : k + m = 0
  · have el : m = -k := by linear_combination h3
    have en : n = -l := by linear_combination h0 - h3
    subst el en
    have hs : starIdx l ≠ starIdx k := by
      intro h; apply hst; rw [starIdx_neg, starIdx_neg]; exact ⟨h, rfl, h⟩
    have e1 : oppW a k (-k) l (-l) = ‖a k‖ ^ 2 * ‖a l‖ ^ 2 := if_pos ⟨rfl, rfl, hs⟩
    have e2 : oppW a k l (-k) (-l) = 0 := if_neg (by rintro ⟨-, -, h⟩; exact h starIdx_neg)
    have e3 : oppW a k (-l) l (-k) = 0 := if_neg (by rintro ⟨h, h', -⟩; exact hs (by
      rw [show k = l by linear_combination -h']))
    rw [e1, e2, e3, add_zero, zero_add]
    refine opp_case hc hk hl hs _ ?_ _ (by ring)
    rw [VV, vv.eq_def k (-k), if_pos (by ring), vv_swap34 k (-l) (-k) l]; ring
  by_cases h4 : k + n = 0
  · have el : n = -k := by linear_combination h4
    have en : m = -l := by linear_combination h0 - h4
    subst el en
    have hs : starIdx l ≠ starIdx k := by
      intro h; apply hst; rw [starIdx_neg, starIdx_neg]; exact ⟨h, h, rfl⟩
    have e1 : oppW a k (-k) l (-l) = ‖a k‖ ^ 2 * ‖a l‖ ^ 2 := if_pos ⟨rfl, rfl, hs⟩
    have e2 : oppW a k l (-l) (-k) = 0 := if_neg (by rintro ⟨h, h', -⟩; exact hs (by
      rw [h, starIdx_neg]))
    have e3 : oppW a k (-l) l (-k) = 0 := if_neg (by rintro ⟨h, h', -⟩; exact hs (by
      rw [show k = l by linear_combination -h']))
    rw [e1, e2, e3, zero_add, zero_add]
    refine opp_case hc hk hl hs _ ?_ _ (by ring)
    rw [VV, vv.eq_def k (-k), if_pos (by ring), vv_swap34 k l (-k) (-l), vv_swap34 k (-l) (-k) l]; ring
  · have hG : Good k l m n := ⟨hk, hl, hm, hn, h0, h2, h3, h4, hst⟩
    have e1 : oppW a k l m n = 0 := if_neg (by rintro ⟨rfl, -, -⟩; exact h2 (by ring))
    have e2 : oppW a k m l n = 0 := if_neg (by rintro ⟨rfl, -, -⟩; exact h3 (by ring))
    have e3 : oppW a k n l m = 0 := if_neg (by rintro ⟨rfl, -, -⟩; exact h4 (by ring))
    rw [VV_good hG, e1, e2, e3]
    simp

lemma sum_oppW (h : IsTrig S a) : ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, oppW a k l m n =
    M2 S a ^ 2 - ∑ u ∈ stars S, M2 (onStar S u) a ^ 2 := by
  classical
  rw [M2_sq_stars]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_eq_single (-k)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_eq_single (-m)]
    · simp [oppW]
    · intro n _ hn; exact if_neg (fun h => hn h.2.1)
    · intro h'; exact absurd (h.neg_mem m hm) h'
  · intro l _ hl
    exact Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => if_neg (fun h => hl h.1)
  · intro h'; exact absurd (h.neg_mem k hk) h'

/-- **Theorem 4.1** for trigonometric polynomials with wave vectors on the two circles:
`m₄(φ) ≥ ∑_θ m₄(φ_θ) + κ (m₂(φ)² - ∑_θ M_θ²)` with `κ = 17/20`. -/
theorem between_stars (hK : ∀ k ∈ S, k ∈ Kset) (h : IsTrig S a) :
    ∑ u ∈ stars S, (M4 (onStar S u) a).re
      + 17 / 20 * (M2 S a ^ 2 - ∑ u ∈ stars S, M2 (onStar S u) a ^ 2) ≤ (M4 S a).re := by
  classical
  have h1 := weighted_nonneg h
  have h2 : (sum4 S (offAmp a)) = M4 S a - ∑ u ∈ stars S, M4 (onStar S u) a := (M4_sub_stars S a).symm
  have s2 : ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, oppW a k m l n =
      ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, oppW a k l m n :=
    Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have s3 : ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, oppW a k n l m =
      ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, oppW a k l m n := by
    rw [← s2]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
  have h3 : 17 / 20 * (M2 S a ^ 2 - ∑ u ∈ stars S, M2 (onStar S u) a ^ 2) =
      ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S,
        17 / 60 * (oppW a k l m n + oppW a k m l n + oppW a k n l m) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [s2, s3, sum_oppW h]; ring
  have h4 : ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S,
        17 / 60 * (oppW a k l m n + oppW a k m l n + oppW a k n l m) ≤
      (sum4 S (fun k l m n => offAmp a k l m n - 1 / 3 * ((VV k l m n : ℂ) * amp a k l m n))).re := by
    rw [sum4_re]
    refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun m hm =>
      Finset.sum_le_sum fun n hn => ?_
    exact pointwise h.conj (hK k hk) (hK l hl) (hK m hm) (hK n hn)
  have h5 : sum4 S (fun k l m n => offAmp a k l m n - 1 / 3 * ((VV k l m n : ℂ) * amp a k l m n)) =
      sum4 S (offAmp a) - sum4 S (fun k l m n => (vv k l m n : ℂ) * amp a k l m n) := by
    have := symmetrize (S := S) (a := a)
    have e : sum4 S (fun k l m n => offAmp a k l m n - 1 / 3 * ((VV k l m n : ℂ) * amp a k l m n)) =
        sum4 S (offAmp a) - 1 / 3 * sum4 S (fun k l m n => (VV k l m n : ℂ) * amp a k l m n) := by
      simp only [sum4, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [e, this]; ring
  rw [h5, h2] at h4
  simp only [Complex.sub_re, Complex.re_sum] at h4
  linarith

end Dodecagonal
