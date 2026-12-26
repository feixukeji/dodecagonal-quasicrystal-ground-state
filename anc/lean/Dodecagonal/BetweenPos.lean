import Dodecagonal.BetweenPoint

/-! # Positivity of the weighted sum over pairs with a fixed nonzero sum -/

namespace Dodecagonal.Between
open Complex Real Finset

lemma q_bounds : (1.9318 : ℝ) < q ∧ q < 1.9319 := by
  have h := q_sq; have h0 := q_pos
  have s1 := s3_lo; have s2 := s3_hi
  rw [Q_eq] at h
  constructor <;> nlinarith

/-- For given `s ≠ 0` at most two unit vectors `k` have `|s - k| = q`. -/
lemma two_roots {s : ℂ} (hs : s ≠ 0) (A : Finset ℂ) (h1 : ∀ k ∈ A, ‖k‖ = 1) (h2 : ∀ k ∈ A, ‖s - k‖ = q) :
    A.card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hc
  have key : ∀ k ∈ A, (starRingEnd ℂ) s * k ^ 2 - ((starRingEnd ℂ) s * s + 1 - (Q : ℂ)) * k + s = 0 := by
    intro k hk
    have e1 := conj_mul_self_of_norm (k := k)
    rw [h1 k hk] at e1
    have e2 := conj_mul_self_of_norm (k := s - k)
    rw [h2 k hk, q_sq, map_sub] at e2
    push_cast at e1
    linear_combination (-(s - k)) * e1 - k * e2
  have a := key x hx
  have b := key y hy
  have c := key z hz
  have hs' : (starRingEnd ℂ) s ≠ 0 := (map_ne_zero _).2 hs
  have d1 : (x - y) * ((starRingEnd ℂ) s * (x + y) - ((starRingEnd ℂ) s * s + 1 - (Q : ℂ))) = 0 := by
    linear_combination a - b
  have d2 : (x - z) * ((starRingEnd ℂ) s * (x + z) - ((starRingEnd ℂ) s * s + 1 - (Q : ℂ))) = 0 := by
    linear_combination a - c
  have d1' := (mul_eq_zero.1 d1).resolve_left (sub_ne_zero.2 hxy)
  have d2' := (mul_eq_zero.1 d2).resolve_left (sub_ne_zero.2 hxz)
  have d3 : (starRingEnd ℂ) s * (y - z) = 0 := by linear_combination d1' - d2'
  exact hyz (sub_eq_zero.1 ((mul_eq_zero.1 d3).resolve_left hs'))

lemma sM_ne {k l : ℂ} (h : sM k l ≠ 0) : (‖k‖ = 1 ∧ ‖l‖ = q) ∨ (‖k‖ = q ∧ ‖l‖ = 1) := by
  unfold sM at h; by_contra hc; exact h (if_neg (fun h' => hc h'.1))
lemma sS_ne {k l : ℂ} (h : sS k l ≠ 0) : ‖k‖ = 1 ∧ ‖l‖ = 1 := by
  unfold sS at h; by_contra hc; exact h (if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩))
lemma sL_ne {k l : ℂ} (h : sL k l ≠ 0) : ‖k‖ = q ∧ ‖l‖ = q := by
  unfold sL at h; by_contra hc; exact h (if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩))
lemma sM_01 (k l : ℂ) : sM k l = 0 ∨ sM k l = 1 := by unfold sM; split_ifs <;> simp

lemma card_mixed {s : ℂ} (hs : s ≠ 0) (P : Finset (ℂ × ℂ)) (hP : ∀ p ∈ P, p.1 + p.2 = s)
    (hM : ∀ p ∈ P, sM p.1 p.2 ≠ 0) : P.card ≤ 4 := by
  classical
  have h1 : (P.filter (fun p => ‖p.1‖ = 1)).card ≤ 2 := by
    rw [← Finset.card_image_of_injOn (f := Prod.fst)]
    · apply two_roots hs
      · intro k hk; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk; exact (Finset.mem_filter.1 hp).2
      · intro k hk; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
        obtain ⟨hp, h⟩ := Finset.mem_filter.1 hp
        have e : s - p.1 = p.2 := by rw [← hP p hp]; ring
        rw [e]
        rcases sM_ne (hM p hp) with h' | h'
        · exact h'.2
        · exact absurd (h'.1.symm.trans h) q_ne_one
    · intro p hp p' hp' e
      have a1 := hP p (Finset.mem_filter.1 hp).1
      have a2 := hP p' (Finset.mem_filter.1 hp').1
      have e : p.1 = p'.1 := e
      ext1
      · exact e
      · have : p.1 + p.2 = p'.1 + p'.2 := a1.trans a2.symm
        rw [e] at this; exact add_left_cancel this
  have h2 : (P.filter (fun p => ¬ ‖p.1‖ = 1)).card ≤ 2 := by
    rw [← Finset.card_image_of_injOn (f := Prod.snd)]
    · apply two_roots hs
      · intro k hk; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
        obtain ⟨hp, h⟩ := Finset.mem_filter.1 hp
        rcases sM_ne (hM p hp) with h' | h'
        · exact absurd h'.1 h
        · exact h'.2
      · intro k hk; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
        obtain ⟨hp, h⟩ := Finset.mem_filter.1 hp
        have e : s - p.2 = p.1 := by rw [← hP p hp]; ring
        rw [e]
        rcases sM_ne (hM p hp) with h' | h'
        · exact absurd h'.1 h
        · exact h'.1
    · intro p hp p' hp' e
      have a1 := hP p (Finset.mem_filter.1 hp).1
      have a2 := hP p' (Finset.mem_filter.1 hp').1
      have e : p.2 = p'.2 := e
      ext1
      · have : p.1 + p.2 = p'.1 + p'.2 := a1.trans a2.symm
        rw [e] at this; exact add_right_cancel this
      · exact e
  have := Finset.card_filter_add_card_filter_not (s := P) (fun p => ‖p.1‖ = 1)
  omega

variable {s : ℂ} {P : Finset (ℂ × ℂ)} {z : ℂ × ℂ → ℂ}

lemma norm_sq_mixed (hs : s ≠ 0) (hP : ∀ p ∈ P, p.1 + p.2 = s) :
    ‖∑ p ∈ P, (sM p.1 p.2 : ℂ) * z p‖ ^ 2 ≤ 4 * ∑ p ∈ P, sM p.1 p.2 * ‖z p‖ ^ 2 := by
  classical
  have e1 : ∑ p ∈ P, (sM p.1 p.2 : ℂ) * z p = ∑ p ∈ P.filter (fun p => sM p.1 p.2 ≠ 0), z p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases sM_01 p.1 p.2 with h | h <;> simp [h]
  have e2 : ∑ p ∈ P, sM p.1 p.2 * ‖z p‖ ^ 2 = ∑ p ∈ P.filter (fun p => sM p.1 p.2 ≠ 0), ‖z p‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases sM_01 p.1 p.2 with h | h <;> simp [h]
  rw [e1, e2]
  set P' := P.filter (fun p => sM p.1 p.2 ≠ 0)
  have hc : P'.card ≤ 4 := card_mixed hs P' (fun p hp => hP p (Finset.mem_filter.1 hp).1)
    (fun p hp => (Finset.mem_filter.1 hp).2)
  have h1 := norm_sum_le P' z
  have h2 := sq_sum_le_card_mul_sum_sq (s := P') (f := fun p => ‖z p‖)
  have h3 : (P'.card : ℝ) ≤ 4 := by exact_mod_cast hc
  have h4 : 0 ≤ ∑ p ∈ P', ‖z p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  calc ‖∑ p ∈ P', z p‖ ^ 2 ≤ (∑ p ∈ P', ‖z p‖) ^ 2 := by gcongr
    _ ≤ P'.card * ∑ p ∈ P', ‖z p‖ ^ 2 := h2
    _ ≤ 4 * ∑ p ∈ P', ‖z p‖ ^ 2 := by gcongr

lemma exists_ne_of_sum {P : Finset (ℂ × ℂ)} {f : ℂ × ℂ → ℂ} (h : ∑ p ∈ P, f p ≠ 0) :
    ∃ p ∈ P, f p ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero h

lemma exist_of (hP : ∀ p ∈ P, p.1 + p.2 = s) {x y w : ℝ}
    (hx : x ≠ 0 → ∑ p ∈ P, (sS p.1 p.2 : ℂ) * z p ≠ 0)
    (hy : y ≠ 0 → ∑ p ∈ P, (sL p.1 p.2 : ℂ) * z p ≠ 0)
    (hw : w ≠ 0 → ∑ p ∈ P, (sM p.1 p.2 : ℂ) * z p ≠ 0) : Exist (‖s‖ ^ 2) x y w := by
  obtain ⟨q1, q2⟩ := q_bounds
  have hn := norm_nonneg s
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, hp, h'⟩ := exists_ne_of_sum (hx h)
    obtain ⟨a, b⟩ := sS_ne (k := p.1) (l := p.2) (by intro e; exact h' (by simp [e]))
    have := norm_add_le p.1 p.2
    rw [hP p hp, a, b] at this
    nlinarith
  · obtain ⟨p, hp, h'⟩ := exists_ne_of_sum (hy h)
    obtain ⟨a, b⟩ := sL_ne (k := p.1) (l := p.2) (by intro e; exact h' (by simp [e]))
    have := norm_add_le p.1 p.2
    rw [hP p hp, a, b] at this
    nlinarith
  · obtain ⟨p, hp, h'⟩ := exists_ne_of_sum (hw h)
    have hab := sM_ne (k := p.1) (l := p.2) (by intro e; exact h' (by simp [e]))
    have h1 := norm_add_le p.1 p.2
    have h2 := norm_sub_le (p.1 + p.2) p.1
    have h3 := norm_sub_le (p.1 + p.2) p.2
    rw [add_sub_cancel_left] at h2
    rw [add_sub_cancel_right] at h3
    rw [hP p hp] at h1 h2 h3
    rcases hab with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at h1 h2 h3 <;> constructor <;> nlinarith

/-- `x ȳ + y x̄` in real terms. -/
lemma re_cross (x y : ℂ) : x * (starRingEnd ℂ) y + y * (starRingEnd ℂ) x
    = ((2 * (x.re * y.re + x.im * y.im) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp <;> ring
lemma re_diag (x : ℂ) : x * (starRingEnd ℂ) x = ((x.re ^ 2 + x.im ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_apply]; congr 1; ring

/-- **Condition (C1) in use**: the quadratic form attached to a pair sum `s ≠ 0`. -/
theorem psd_local (hs : s ≠ 0) (hP : ∀ p ∈ P, p.1 + p.2 = s) (hsw : ∀ p ∈ P, p.swap ∈ P)
    (hz : ∀ p, z p.swap = z p) :
    0 ≤ (∑ p ∈ P, ∑ p' ∈ P, (vv p.1 p.2 (-p'.1) (-p'.2) : ℂ) * (z p * (starRingEnd ℂ) (z p'))).re := by
  classical
  set t := ‖s‖ ^ 2 with ht
  set x := ∑ p ∈ P, (sS p.1 p.2 : ℂ) * z p with hx
  set y := ∑ p ∈ P, (sL p.1 p.2 : ℂ) * z p with hy
  set w := ∑ p ∈ P, (sM p.1 p.2 : ℂ) * z p with hw
  set N := ∑ p ∈ P, sM p.1 p.2 * ‖z p‖ ^ 2 with hN
  have hcx : ∀ (σ : ℂ → ℂ → ℝ), (starRingEnd ℂ) (∑ p ∈ P, (σ p.1 p.2 : ℂ) * z p)
      = ∑ p ∈ P, (σ p.1 p.2 : ℂ) * (starRingEnd ℂ) (z p) := by
    intro σ; rw [map_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, Complex.conj_ofReal]
  have prod : ∀ (σ σ' : ℂ → ℂ → ℝ), (∑ p ∈ P, (σ p.1 p.2 : ℂ) * z p) *
      (starRingEnd ℂ) (∑ p ∈ P, (σ' p.1 p.2 : ℂ) * z p) = ∑ p ∈ P, ∑ p' ∈ P,
        ((σ p.1 p.2 : ℂ) * (σ' p'.1 p'.2 : ℂ)) * (z p * (starRingEnd ℂ) (z p')) := by
    intro σ σ'
    rw [hcx, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    ring
  -- the diagonal contribution
  have diag : ∑ p ∈ P, ∑ p' ∈ P, ((if Opp p.1 p.2 (-p'.1) (-p'.2) then (1 : ℝ) else 0 : ℝ) : ℂ) *
      ((sM p.1 p.2 : ℂ) * (sM p'.1 p'.2 : ℂ)) * (z p * (starRingEnd ℂ) (z p')) = ((2 * N : ℝ) : ℂ) := by
    rw [hN, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases h0 : sM p.1 p.2 = 0
    · simp [h0]
    have h1 : sM p.1 p.2 = 1 := (sM_01 _ _).resolve_left h0
    have hne : p ≠ p.swap := by
      intro e
      have e1 : p.1 = p.2 := congrArg Prod.fst e
      rcases sM_ne h0 with h | h
      · rw [e1] at h; exact q_ne_one (h.2.symm.trans h.1)
      · rw [e1] at h; exact q_ne_one (h.1.symm.trans h.2)
    have hO : ∀ p' : ℂ × ℂ, Opp p.1 p.2 (-p'.1) (-p'.2) ↔ p' = p ∨ p' = p.swap := by
      intro p'
      unfold Opp
      rw [neg_inj, neg_inj, neg_inj, neg_inj, Prod.ext_iff, Prod.ext_iff]
      simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← Finset.sum_subset (s₁ := {p, p.swap})]
    · rw [Finset.sum_pair hne, hz]
      have h2 : sM p.swap.1 p.swap.2 = 1 := by
        rw [Prod.fst_swap, Prod.snd_swap, sM_comm]; exact h1
      rw [if_pos ((hO p).2 (Or.inl rfl)), if_pos ((hO p.swap).2 (Or.inr rfl)), h1, h2, re_diag]
      have : ‖z p‖ ^ 2 = (z p).re ^ 2 + (z p).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h3 : ((‖z p‖ : ℂ)) ^ 2 = (((z p).re ^ 2 + (z p).im ^ 2 : ℝ) : ℂ) := by
        rw [← this]; push_cast; ring
      rw [h3]; push_cast; ring
    · intro p' hp'
      rcases Finset.mem_insert.1 hp' with h | h
      · rw [h]; exact hp
      · rw [Finset.mem_singleton.1 h]; exact hsw p hp
    · intro p' _ hp'
      rw [if_neg]
      · simp
      · rw [hO]; intro h; apply hp'
        rcases h with h | h <;> simp [h]
  have total : ∑ p ∈ P, ∑ p' ∈ P, (vv p.1 p.2 (-p'.1) (-p'.2) : ℂ) * (z p * (starRingEnd ℂ) (z p'))
      = (gS t : ℂ) * (x * (starRingEnd ℂ) x) + (gL t : ℂ) * (y * (starRingEnd ℂ) y)
        + (fC t : ℂ) * (x * (starRingEnd ℂ) y + y * (starRingEnd ℂ) x)
        + (fA t : ℂ) * (x * (starRingEnd ℂ) w + w * (starRingEnd ℂ) x)
        + (fB t : ℂ) * (y * (starRingEnd ℂ) w + w * (starRingEnd ℂ) y)
        + (fD t : ℂ) * (w * (starRingEnd ℂ) w) + ((gM t - fD t : ℝ) : ℂ) * ((2 * N : ℝ) : ℂ) := by
    rw [← diag, hx, hy, hw]
    simp only [prod, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' => ?_
    rw [vv, if_neg (by rw [hP p hp]; exact hs), hP p hp, sS_neg, sL_neg, sM_neg, ww, ← ht]
    split_ifs <;> push_cast <;> ring
  rw [total, re_diag, re_diag, re_diag, re_cross, re_cross, re_cross]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  have ht0 : 0 ≤ t := by positivity
  have nz : ∀ {u : ℂ}, u.re ≠ 0 → u ≠ 0 := by rintro u h rfl; exact h rfl
  have nz' : ∀ {u : ℂ}, u.im ≠ 0 → u ≠ 0 := by rintro u h rfl; exact h rfl
  have f1 := form_nonneg ht0 (exist_of (z := z) hP (x := x.re) (y := y.re) (w := w.re) nz nz nz)
  have f2 := form_nonneg ht0 (exist_of (z := z) hP (x := x.im) (y := y.im) (w := w.im) nz' nz' nz')
  have hwN : w.re ^ 2 + w.im ^ 2 ≤ 4 * N := by
    have := norm_sq_mixed (z := z) hs hP
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    linarith
  have hgm : (gM t - fD t) * (w.re ^ 2 + w.im ^ 2) ≤ (gM t - fD t) * (4 * N) := by
    by_cases h0 : w = 0
    · by_cases hN0 : N = 0
      · rw [h0, hN0]; simp
      · -- some active mixed pair exists, hence the range condition holds
        obtain ⟨p, hp, hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hN ▸ hN0)
        have hE := form_nonneg ht0 (exist_of (P := {p}) (z := fun _ => 1) (s := s) (x := 0) (y := 0) (w := 1)
          (by simpa using hP p hp) (by simp) (by simp)
          (by intro _; simp only [Finset.sum_singleton, mul_one]
              intro e; apply hp'; rw [Complex.ofReal_eq_zero.1 e, zero_mul]))
        exact mul_le_mul_of_nonneg_left hwN (hE.2 one_ne_zero)
    · have h1 : 0 ≤ gM t - fD t := by
        by_cases hr : w.re = 0
        · exact f2.2 (fun hi => h0 (Complex.ext hr hi))
        · exact f1.2 hr
      exact mul_le_mul_of_nonneg_left hwN h1
  have f1' := f1.1
  have f2' := f2.1
  unfold form at f1' f2'
  linarith

end Dodecagonal.Between
