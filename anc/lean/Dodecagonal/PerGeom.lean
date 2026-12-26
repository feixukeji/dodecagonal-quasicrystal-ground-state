import Dodecagonal.PerAlg

/-! # Dual lattices with a large cell: the resonant triads near the circles are isolated

Steps 1–3 of the proof of Proposition 9.3.  Cross products of lattice vectors are integer multiples of the
area `A` of a cell; near the circles they are close to numbers of `½ ℤ[√3]`, and a nonzero element of `ℤ[√3]` with small
coefficients is not small. -/

namespace Dodecagonal
open Complex Finset

/-- the cross product -/
def crs (k l : ℂ) : ℝ := k.re * l.im - k.im * l.re

lemma normsq_eq (k : ℂ) : ‖k‖ ^ 2 = k.re ^ 2 + k.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- the lattice of wave vectors of functions with periods of length at most `ℓ` -/
structure DualLat (Λ : AddSubgroup ℂ) (ℓ : ℝ) : Prop where
  one_le : 1 ≤ ℓ
  sep : ∀ k ∈ Λ, k ≠ 0 → 6 / ℓ ≤ ‖k‖
  area : ∃ A : ℝ, 1 / ℓ ^ 2 ≤ A ∧ ∀ k ∈ Λ, ∀ l ∈ Λ, ∃ n : ℤ, crs k l = n * A

/-- a nonzero element of `ℤ[√3]` with coefficients at most `B` is at least `1/(3B)` -/
lemma norm_lb {p r : ℤ} {B : ℝ} (hB : 0 < B) (hp : |(p : ℝ)| ≤ B) (hr : |(r : ℝ)| ≤ B) (h : |p + r * √3| < 1 / (3 * B)) :
    p = 0 ∧ r = 0 := by
  have h3 := sqrt3_sq
  by_contra hne
  have h1 : p ^ 2 - 3 * r ^ 2 ≠ 0 := by
    intro h0
    by_cases hr0 : r = 0
    · subst hr0
      apply hne; refine ⟨?_, rfl⟩
      have : p ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    · have : Irrational √3 := by
        have := Nat.Prime.irrational_sqrt (p := 3) (by norm_num); exact_mod_cast this
      apply this
      refine ⟨|(p : ℚ) / r|, ?_⟩
      have hr1 : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
      have h2 : ((p : ℝ) / r) ^ 2 = 3 := by
        rw [div_pow, div_eq_iff (by positivity)]
        have : (p : ℝ) ^ 2 - 3 * r ^ 2 = 0 := by exact_mod_cast h0
        linarith
      push_cast
      rw [← h2, Real.sqrt_sq_eq_abs, abs_div]
  have h2 : (1 : ℝ) ≤ |(p : ℝ) ^ 2 - 3 * r ^ 2| := by
    have : (1 : ℤ) ≤ |p ^ 2 - 3 * r ^ 2| := Int.one_le_abs h1
    exact_mod_cast this
  have h4 : (p : ℝ) ^ 2 - 3 * r ^ 2 = (p + r * √3) * (p - r * √3) := by
    linear_combination ((r : ℝ) ^ 2) * h3
  rw [h4, abs_mul] at h2
  have h5 : |(p : ℝ) - r * √3| ≤ 3 * B := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos sqrt3_pos]
    nlinarith [sqrt3_lt, sqrt3_pos, abs_nonneg (r : ℝ)]
  have h6 : |p + r * √3| * |(p : ℝ) - r * √3| < 1 := by
    calc _ ≤ |p + r * √3| * (3 * B) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      _ < 1 / (3 * B) * (3 * B) := mul_lt_mul_of_pos_right h (by positivity)
      _ = 1 := by field_simp
  linarith

/-- the squared radii `1` and `Q` -/
noncomputable def radN (e : Fin 2) : ℝ := (1 + e.1 : ℕ) + (e.1 : ℕ) * √3

lemma radN_zero : radN 0 = 1 := by simp [radN]
lemma radN_one : radN 1 = Q := by simp [radN, Q]
lemma radN_bds (e : Fin 2) : 1 ≤ radN e ∧ radN e ≤ 3.74 := by
  fin_cases e
  · change 1 ≤ radN 0 ∧ radN 0 ≤ _; rw [radN_zero]; norm_num
  · change 1 ≤ radN 1 ∧ radN 1 ≤ _; rw [radN_one, Q]; constructor <;> linarith [sqrt3_lt, sqrt3_gt]

/-- the cross products of the triads, doubled -/
def uvx : ℕ → ℤ × ℤ := fun s => if s = 0 then (0, 1) else if s = 1 then (1, 0) else if s = 2 then (2, 1) else (3, 2)
noncomputable def xs (s : ℕ) : ℝ := (uvx s).1 + (uvx s).2 * √3

lemma heron_exact (e₁ e₂ e₃ : Fin 2) : 4 * radN e₁ * radN e₂ - (radN e₃ - radN e₁ - radN e₂) ^ 2 = xs (e₁.1 + e₂.1 + e₃.1) ^ 2 := by
  have h3 := sqrt3_sq
  fin_cases e₁ <;> fin_cases e₂ <;> fin_cases e₃ <;> simp [radN, xs, uvx] <;> nlinarith

lemma xs_ge (s : ℕ) : 1 ≤ xs s := by
  unfold xs uvx
  split_ifs <;> simp <;> linarith [sqrt3_gt]

lemma heron_lip {a b c a' b' c' ε : ℝ} (ha : 0 ≤ a ∧ a ≤ 4) (hb : 0 ≤ b ∧ b ≤ 4) (hc : 0 ≤ c ∧ c ≤ 4)
    (ha' : 0 ≤ a' ∧ a' ≤ 4) (hb' : 0 ≤ b' ∧ b' ≤ 4) (hc' : 0 ≤ c' ∧ c' ≤ 4) (h1 : |a - a'| ≤ ε) (h2 : |b - b'| ≤ ε) (h3 : |c - c'| ≤ ε) :
    |(4 * a * b - (c - a - b) ^ 2) - (4 * a' * b' - (c' - a' - b') ^ 2)| ≤ 48 * ε := by
  have e : (4 * a * b - (c - a - b) ^ 2) - (4 * a' * b' - (c' - a' - b') ^ 2)
      = (a - a') * (2 * b + 2 * c - a - a') + (b - b') * (2 * a' + 2 * c - b - b') + (c - c') * (2 * a' + 2 * b' - c - c') := by ring
  have k : ∀ x y, |x| ≤ ε → |y| ≤ 16 → |x * y| ≤ 16 * ε := by
    intro x y hx hy; rw [abs_mul]
    have := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx); linarith
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have t1 := k _ (2 * b + 2 * c - a - a') h1 (abs_le.2 ⟨by linarith, by linarith⟩)
  have t2 := k _ (2 * a' + 2 * c - b - b') h2 (abs_le.2 ⟨by linarith, by linarith⟩)
  have t3 := k _ (2 * a' + 2 * b' - c - c') h3 (abs_le.2 ⟨by linarith, by linarith⟩)
  linarith

/-- the wave vectors near the circles -/
def nearK (δ : ℝ) (k : ℂ) : Prop := |‖k‖ - 1| < δ ∨ |‖k‖ - q| < δ

lemma q_bds : 1.93 < q ∧ q < 1.94 := by
  have h := q_sq
  have h0 := q_pos
  unfold Q at h
  constructor <;> nlinarith [sqrt3_gt, sqrt3_lt]

lemma nearK.radN {δ : ℝ} (hδ : δ ≤ 1 / 100) {k : ℂ} (h : nearK δ k) : ∃ e, |‖k‖ ^ 2 - Dodecagonal.radN e| ≤ 5 * δ := by
  have h0 := norm_nonneg k
  have hq := q_bds
  rcases h with h | h
  · refine ⟨0, ?_⟩
    rw [radN_zero, show ‖k‖ ^ 2 - 1 = (‖k‖ - 1) * (‖k‖ + 1) by ring, abs_mul]
    have h1 := abs_lt.1 h
    rw [abs_of_nonneg (a := ‖k‖ + 1) (by positivity)]
    nlinarith [abs_nonneg (‖k‖ - 1)]
  · refine ⟨1, ?_⟩
    rw [radN_one, ← q_sq, show ‖k‖ ^ 2 - q ^ 2 = (‖k‖ - q) * (‖k‖ + q) by ring, abs_mul]
    have h1 := abs_lt.1 h
    rw [abs_of_nonneg (a := ‖k‖ + q) (by linarith)]
    nlinarith [abs_nonneg (‖k‖ - q)]

section
variable {Λ : AddSubgroup ℂ} {ℓ : ℝ} (hΛ : DualLat Λ ℓ) {ε : ℝ} (hε : ε ≤ 1 / (20000 * ℓ ^ 4))
include hΛ hε

lemma eps_small : ε ≤ 1 / 20000 := by
  refine hε.trans ?_
  have h1 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hΛ.one_le
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

omit hΛ hε in
lemma inner_of_sum {k l m : ℂ} (h : k + l + m = 0) : 2 * (k.re * l.re + k.im * l.im) = ‖m‖ ^ 2 - ‖k‖ ^ 2 - ‖l‖ ^ 2 := by
  have e : m = -k - l := by linear_combination h
  rw [normsq_eq, normsq_eq, normsq_eq, e]; simp; ring

/-- the cross product of a triad -/
lemma crs_triad {k l m : ℂ} {e₁ e₂ e₃ : Fin 2} (h : k + l + m = 0) (h1 : |‖k‖ ^ 2 - radN e₁| ≤ ε) (h2 : |‖l‖ ^ 2 - radN e₂| ≤ ε)
    (h3 : |‖m‖ ^ 2 - radN e₃| ≤ ε) : |2 * |crs k l| - xs (e₁.1 + e₂.1 + e₃.1)| ≤ 48 * ε := by
  have hs := eps_small hΛ hε
  have b : ∀ {z : ℂ} {e : Fin 2}, |‖z‖ ^ 2 - radN e| ≤ ε → 0 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 4 := by
    intro z e h
    have := abs_le.1 h
    have := radN_bds e
    exact ⟨by positivity, by linarith⟩
  have b' : ∀ e, 0 ≤ radN e ∧ radN e ≤ 4 := fun e => by have := radN_bds e; constructor <;> linarith
  have g := heron_lip (b h1) (b h2) (b h3) (b' e₁) (b' e₂) (b' e₃) h1 h2 h3
  rw [heron_exact] at g
  have e : 4 * ‖k‖ ^ 2 * ‖l‖ ^ 2 - (‖m‖ ^ 2 - ‖k‖ ^ 2 - ‖l‖ ^ 2) ^ 2 = (2 * |crs k l|) ^ 2 := by
    rw [← inner_of_sum h, mul_pow 2 |crs k l|, sq_abs, normsq_eq, normsq_eq, crs]; ring
  rw [e, show (2 * |crs k l|) ^ 2 - xs (e₁.1 + e₂.1 + e₃.1) ^ 2
    = (2 * |crs k l| - xs (e₁.1 + e₂.1 + e₃.1)) * (2 * |crs k l| + xs (e₁.1 + e₂.1 + e₃.1)) by ring, abs_mul] at g
  have g1 := xs_ge (e₁.1 + e₂.1 + e₃.1)
  have g2 : 1 ≤ |2 * |crs k l| + xs (e₁.1 + e₂.1 + e₃.1)| := by
    rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg (crs k l)]
  nlinarith [abs_nonneg (2 * |crs k l| - xs (e₁.1 + e₂.1 + e₃.1))]

omit hΛ hε in
lemma crs_le (k l : ℂ) : |crs k l| ≤ ‖k‖ * ‖l‖ := by
  rw [← abs_of_nonneg (a := ‖k‖ * ‖l‖) (by positivity)]
  refine sq_le_sq.1 ?_
  rw [mul_pow, normsq_eq, normsq_eq, crs]
  nlinarith [sq_nonneg (k.re * l.re + k.im * l.im)]

omit hε in
lemma int_le {A : ℝ} (hA : 1 / ℓ ^ 2 ≤ A) {k l : ℂ} (hk : ‖k‖ ≤ 2) (hl : ‖l‖ ≤ 2) {n : ℤ} (h : crs k l = n * A) :
    |(n : ℝ)| ≤ 4 * ℓ ^ 2 := by
  have h1 := hΛ.one_le
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have h2 := crs_le k l
  rw [h, abs_mul, abs_of_pos hA0] at h2
  have h3 : |(n : ℝ)| * A ≤ 4 := h2.trans (by nlinarith [norm_nonneg k, norm_nonneg l])
  have h4 : |(n : ℝ)| * (1 / ℓ ^ 2) ≤ 4 := (mul_le_mul_of_nonneg_left hA (abs_nonneg _)).trans h3
  rw [mul_one_div, div_le_iff₀ (by positivity)] at h4
  exact h4

lemma eps_ell {x : ℝ} (hx : x ≤ 500 * ℓ ^ 2 * ε) (hε0 : 0 ≤ ε) : x < 1 / (3 * (12 * ℓ ^ 2)) := by
  have h1 := hΛ.one_le
  have h2 : 500 * ℓ ^ 2 * ε ≤ 500 * ℓ ^ 2 * (1 / (20000 * ℓ ^ 4)) := mul_le_mul_of_nonneg_left hε (by positivity)
  have h3 : 500 * ℓ ^ 2 * (1 / (20000 * ℓ ^ 4)) = 1 / (40 * ℓ ^ 2) := by field_simp; norm_num
  have h4 : 1 / (40 * ℓ ^ 2) < 1 / (3 * (12 * ℓ ^ 2)) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith [sq_pos_of_pos (by linarith : 0 < ℓ)])
  linarith

omit hΛ hε in
lemma norm_le_two {k : ℂ} {e : Fin 2} (hε1 : ε ≤ 1 / 20000) (h : |‖k‖ ^ 2 - radN e| ≤ ε) : ‖k‖ ≤ 2 := by
  have h1 := (abs_le.1 h).2
  have h2 := (radN_bds e).2
  nlinarith [norm_nonneg k]

omit hΛ hε in
lemma uvx_bd (s : ℕ) : |((uvx s).1 : ℝ)| ≤ 3 ∧ |((uvx s).2 : ℝ)| ≤ 3 := by
  unfold uvx; split_ifs <;> norm_num

omit hΛ hε in
lemma uvx_inj {s s' : ℕ} (hs : s ≤ 3) (hs' : s' ≤ 3) (h : (uvx s).1 * (uvx s').2 = (uvx s').1 * (uvx s).2) : s = s' := by
  interval_cases s <;> interval_cases s' <;> simp_all [uvx]

set_option maxHeartbeats 1000000 in
/-- the oriented version of the uniqueness of triads -/
lemma uniq_oriented (hε0 : 0 ≤ ε) {k l m l' m' : ℂ} {e₁ e₂ e₃ e₂' e₃' : Fin 2} (hk : k ∈ Λ) (hl : l ∈ Λ) (hl' : l' ∈ Λ)
    (h : k + l + m = 0) (h' : k + l' + m' = 0) (h1 : |‖k‖ ^ 2 - radN e₁| ≤ ε) (h2 : |‖l‖ ^ 2 - radN e₂| ≤ ε)
    (h3 : |‖m‖ ^ 2 - radN e₃| ≤ ε) (h2' : |‖l'‖ ^ 2 - radN e₂'| ≤ ε) (h3' : |‖m'‖ ^ 2 - radN e₃'| ≤ ε)
    (hs : e₂.1 + e₃.1 = e₂'.1 + e₃'.1) (hc : crs k l' = crs k l) : l' = l := by
  have hl1 := hΛ.one_le
  have hs1 := eps_small hΛ hε
  have i1 := inner_of_sum h
  have i2 := inner_of_sum h'
  have h3s := sqrt3_sq
  -- `d = l' - l` is parallel to `k`
  set d := l' - l with hd
  have hdΛ : d ∈ Λ := Λ.sub_mem hl' hl
  have hdc : crs k d = 0 := by
    rw [show crs k d = crs k l' - crs k l by rw [hd]; simp only [crs, Complex.sub_re, Complex.sub_im]; ring, hc, sub_self]
  set z := k.re * d.re + k.im * d.im with hz
  have hz1 : 2 * z = (‖m'‖ ^ 2 - ‖l'‖ ^ 2) - (‖m‖ ^ 2 - ‖l‖ ^ 2) := by
    rw [hz, hd]; simp only [Complex.sub_re, Complex.sub_im]; linarith
  have hkd : ‖k‖ ^ 2 * ‖d‖ ^ 2 = z ^ 2 := by
    rw [normsq_eq, normsq_eq, hz]
    unfold crs at hdc
    linear_combination (k.re * d.im - k.im * d.re) * hdc
  have k1 : 0.99 ≤ ‖k‖ ^ 2 := by have := (abs_le.1 h1).1; have := (radN_bds e₁).1; linarith
  have t1 := abs_le.1 h2; have t2 := abs_le.1 h3; have t3 := abs_le.1 h2'; have t4 := abs_le.1 h3'
  by_cases he : e₂ = e₂'
  · have he' : e₃ = e₃' := by subst he; exact Fin.ext (by omega)
    subst he; subst he'
    have hz2 : |z| ≤ 2 * ε := abs_le.2 ⟨by linarith, by linarith⟩
    by_contra hne
    have hd0 : d ≠ 0 := sub_ne_zero.2 hne
    have hsep := hΛ.sep d hdΛ hd0
    have h6 : 6 / ℓ ≥ 1 / ℓ ^ 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h7 : (1 / ℓ ^ 2) ^ 2 ≤ ‖d‖ ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h8 : z ^ 2 ≤ (2 * ε) ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg _) hz2 2
    have h9 : ε ^ 2 ≤ 1 / 20000 * (1 / (20000 * ℓ ^ 4)) := by
      rw [pow_two]; exact mul_le_mul hs1 hε hε0 (by norm_num)
    have h10 : (1 / ℓ ^ 2) ^ 2 = 1 / ℓ ^ 4 := by rw [div_pow, one_pow, ← pow_mul]
    have h11 : 1 / (20000 * ℓ ^ 4) = 1 / 20000 * (1 / ℓ ^ 4) := by rw [one_div_mul_one_div]
    have h12 : 0 < 1 / ℓ ^ 4 := by positivity
    rw [h10] at h7; rw [h11] at h9
    nlinarith
  · exfalso
    obtain ⟨A, hA, hint⟩ := hΛ.area
    obtain ⟨n, hn⟩ := hint k hk l hl
    obtain ⟨j, hj⟩ := hint l hl l' hl'
    have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
    have n1 := norm_le_two hs1 h1
    have n2 := norm_le_two hs1 h2
    have n3 := norm_le_two hs1 h2'
    have b1 := int_le hΛ hA n1 n2 hn
    have b2 := int_le hΛ hA n2 n3 hj
    -- `z ≈ ρ_l - ρ_l'`
    obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℤ, |(σ : ℝ)| ≤ 1 ∧ σ ≠ 0 ∧ |z - σ * (1 + √3)| ≤ 2 * ε := by
      have hq0 := radN_zero
      have hq1 := radN_one
      unfold Q at hq1
      fin_cases e₂ <;> fin_cases e₂' <;> fin_cases e₃ <;> fin_cases e₃' <;> simp at he hs
      · refine ⟨-1, by norm_num, by norm_num, ?_⟩
        change _ ∧ _ at t1 t2 t3 t4
        simp only [Fin.mk_zero, Fin.zero_eta, Fin.mk_one, hq0, hq1] at t1 t2 t3 t4
        exact abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      · refine ⟨1, by norm_num, by norm_num, ?_⟩
        simp only [Fin.mk_zero, Fin.zero_eta, Fin.mk_one, hq0, hq1] at t1 t2 t3 t4
        exact abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    obtain ⟨hσ0, hσz⟩ := hσ'
    -- the integer relation
    have rel : (j : ℝ) * ‖k‖ ^ 2 = -(n * z) := by
      have e1 : crs l l' = crs l d := by rw [hd]; simp only [crs, Complex.sub_re, Complex.sub_im]; ring
      have e2 : crs l d * ‖k‖ ^ 2 = -(crs k l * z) := by
        rw [normsq_eq, hz]; unfold crs at hdc ⊢
        linear_combination (l.re * k.re + l.im * k.im) * hdc
      rw [← e1, hj, hn] at e2
      have : A * ((j : ℝ) * ‖k‖ ^ 2 + n * z) = 0 := by linear_combination e2
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hA0.ne'
      · linarith
    have small : |((j * (1 + e₁.1 : ℕ) + n * σ : ℤ) : ℝ) + ((j * (e₁.1 : ℕ) + n * σ : ℤ) : ℝ) * √3| ≤ 500 * ℓ ^ 2 * ε := by
      have e1 : ((j * (1 + e₁.1 : ℕ) + n * σ : ℤ) : ℝ) + ((j * (e₁.1 : ℕ) + n * σ : ℤ) : ℝ) * √3
          = j * (radN e₁ - ‖k‖ ^ 2) + n * (σ * (1 + √3) - z) := by
        rw [radN]; push_cast; linear_combination rel
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_sub_comm (radN e₁), abs_sub_comm _ z]
      have s1 := mul_le_mul b2 h1 (abs_nonneg _) (by positivity)
      have s2 := mul_le_mul b1 hσz (abs_nonneg _) (by positivity)
      nlinarith [mul_nonneg (sq_nonneg ℓ) hε0]
    have b3 : |(n : ℝ) * σ| ≤ 4 * ℓ ^ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (n : ℝ), abs_nonneg (σ : ℝ)]
    have e1le : (e₁.1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : e₁.1 ≤ 1)
    have b4 : |(j : ℝ) * (e₁.1 : ℕ)| ≤ 4 * ℓ ^ 2 := by
      rw [abs_mul, Nat.abs_cast]; nlinarith [abs_nonneg (j : ℝ)]
    have c1 : |((j * (1 + e₁.1 : ℕ) + n * σ : ℤ) : ℝ)| ≤ 12 * ℓ ^ 2 := by
      push_cast
      rw [show (j : ℝ) * (1 + (e₁.1 : ℝ)) + n * σ = j + (j * (e₁.1 : ℝ)) + n * σ by ring]
      exact (abs_add_three _ _ _).trans (by linarith)
    have c2 : |((j * (e₁.1 : ℕ) + n * σ : ℤ) : ℝ)| ≤ 12 * ℓ ^ 2 := by
      push_cast
      have := sq_nonneg ℓ
      exact (abs_add_le _ _).trans (by linarith)
    obtain ⟨r1, r2⟩ := norm_lb (by positivity) c1 c2 (eps_ell hΛ hε small hε0)
    have hj0 : j = 0 := by push_cast at r1 r2; linarith
    rw [hj0, zero_mul, zero_add] at r2
    have hn0 : n = 0 := (mul_eq_zero.1 r2).resolve_right hσ0
    have g := crs_triad hΛ hε h h1 h2 h3
    rw [hn, hn0] at g
    simp only [Int.cast_zero, zero_mul, abs_zero, mul_zero, zero_sub, abs_neg] at g
    rw [abs_of_nonneg (by linarith [xs_ge (e₁.1 + e₂.1 + e₃.1)])] at g
    linarith [xs_ge (e₁.1 + e₂.1 + e₃.1)]

set_option maxHeartbeats 1000000 in
/-- Steps 1–3: the set of lattice vectors near the circles has the structure of isolated triads -/
theorem triadSet {N : Finset ℂ} (hε0 : 0 ≤ ε) (hN : ∀ k ∈ N, k ∈ Λ ∧ ∃ e, |‖k‖ ^ 2 - radN e| ≤ ε) (hneg : ∀ k ∈ N, -k ∈ N) :
    TriadSet N := by
  have hl1 := hΛ.one_le
  have hs1 := eps_small hΛ hε
  obtain ⟨A, hA, hint⟩ := hΛ.area
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hcne : ∀ k ∈ N, ∀ l ∈ N, ∀ m ∈ N, k + l + m = 0 → crs k l ≠ 0 := by
    intro k hk l hl m hm h h0
    obtain ⟨-, e₁, h1⟩ := hN k hk
    obtain ⟨-, e₂, h2⟩ := hN l hl
    obtain ⟨-, e₃, h3⟩ := hN m hm
    have g := crs_triad hΛ hε h h1 h2 h3
    rw [h0] at g
    simp only [abs_zero, mul_zero, zero_sub, abs_neg] at g
    rw [abs_of_nonneg (by linarith [xs_ge (e₁.1 + e₂.1 + e₃.1)])] at g
    linarith [xs_ge (e₁.1 + e₂.1 + e₃.1)]
  refine ⟨hneg, fun h => ?_, fun k hk h => ?_, fun k hk l hl m hm l' hl' m' hm' h h' => ?_, fun k hk l hl m hm h n₁ n₂ h0 => ?_,
    fun k hk l hl m hm h n₁ n₂ hn₁ hn₂ hv => ?_⟩
  · obtain ⟨-, e, h1⟩ := hN 0 h
    rw [norm_zero] at h1
    have := (abs_le.1 h1).1
    have := (radN_bds e).1
    linarith
  · obtain ⟨-, e, h1⟩ := hN k hk
    obtain ⟨-, e', h2⟩ := hN _ h
    have e1 : ‖k + k‖ ^ 2 = 4 * ‖k‖ ^ 2 := by rw [← two_mul, norm_mul, Complex.norm_ofNat]; ring
    rw [e1] at h2
    have t1 := abs_le.1 h1; have t2 := abs_le.1 h2
    have := (radN_bds e).1; have := (radN_bds e').2
    linarith
  · obtain ⟨hkΛ, e₁, h1⟩ := hN k hk
    obtain ⟨hlΛ, e₂, h2⟩ := hN l hl
    obtain ⟨hmΛ, e₃, h3⟩ := hN m hm
    obtain ⟨hlΛ', e₂', h2'⟩ := hN l' hl'
    obtain ⟨hmΛ', e₃', h3'⟩ := hN m' hm'
    obtain ⟨n, hn⟩ := hint k hkΛ l hlΛ
    obtain ⟨n', hn'⟩ := hint k hkΛ l' hlΛ'
    have b1 := int_le hΛ hA (norm_le_two hs1 h1) (norm_le_two hs1 h2) hn
    have b2 := int_le hΛ hA (norm_le_two hs1 h1) (norm_le_two hs1 h2') hn'
    set s := e₁.1 + e₂.1 + e₃.1 with hs
    set s' := e₁.1 + e₂'.1 + e₃'.1 with hs'
    have g := crs_triad hΛ hε h h1 h2 h3
    have g' := crs_triad hΛ hε h' h1 h2' h3'
    rw [hn, abs_mul, abs_of_pos hA0] at g
    rw [hn', abs_mul, abs_of_pos hA0] at g'
    have small : |((|n'| * (uvx s).1 - |n| * (uvx s').1 : ℤ) : ℝ) + ((|n'| * (uvx s).2 - |n| * (uvx s').2 : ℤ) : ℝ) * √3|
        ≤ 500 * ℓ ^ 2 * ε := by
      have e1 : ((|n'| * (uvx s).1 - |n| * (uvx s').1 : ℤ) : ℝ) + ((|n'| * (uvx s).2 - |n| * (uvx s').2 : ℤ) : ℝ) * √3
          = -(|(n' : ℝ)| * (2 * (|(n : ℝ)| * A) - xs s)) + |(n : ℝ)| * (2 * (|(n' : ℝ)| * A) - xs s') := by
        rw [xs, xs]; push_cast; ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_abs, abs_abs]
      have s1 := mul_le_mul b2 g (abs_nonneg _) (by positivity)
      have s2 := mul_le_mul b1 g' (abs_nonneg _) (by positivity)
      nlinarith [mul_nonneg (sq_nonneg ℓ) hε0]
    have bd : ∀ (x y : ℤ) (u v : ℤ), |(x : ℝ)| ≤ 4 * ℓ ^ 2 → |(y : ℝ)| ≤ 4 * ℓ ^ 2 → 0 ≤ u → 0 ≤ v → (u : ℝ) ≤ 3 → (v : ℝ) ≤ 3 →
        |((|x| * u - |y| * v : ℤ) : ℝ)| ≤ 12 * ℓ ^ 2 := by
      intro x y u v hx hy hu hv hu' hv'
      have hu0 : (0 : ℝ) ≤ u := by exact_mod_cast hu
      have hv0 : (0 : ℝ) ≤ v := by exact_mod_cast hv
      have q1 := mul_le_mul hx hu' hu0 (by positivity)
      have q2 := mul_le_mul hy hv' hv0 (by positivity)
      have q3 : 0 ≤ |(x : ℝ)| * u := by positivity
      have q4 : 0 ≤ |(y : ℝ)| * v := by positivity
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have uv0 : ∀ s, 0 ≤ (uvx s).1 ∧ 0 ≤ (uvx s).2 := fun s => by unfold uvx; split_ifs <;> norm_num
    have uv3 : ∀ s, ((uvx s).1 : ℝ) ≤ 3 ∧ ((uvx s).2 : ℝ) ≤ 3 := fun s =>
      ⟨(le_abs_self _).trans (uvx_bd s).1, (le_abs_self _).trans (uvx_bd s).2⟩
    obtain ⟨r1, r2⟩ := norm_lb (by positivity) (bd n' n _ _ b2 b1 (uv0 s).1 (uv0 s').1 (uv3 s).1 (uv3 s').1)
      (bd n' n _ _ b2 b1 (uv0 s).2 (uv0 s').2 (uv3 s).2 (uv3 s').2) (eps_ell hΛ hε small hε0)
    have hn0 : n ≠ 0 := by
      rintro rfl; exact hcne k hk l hl m hm h (by rw [hn]; simp)
    have hn0' : n' ≠ 0 := by
      rintro rfl; exact hcne k hk l' hl' m' hm' h' (by rw [hn']; simp)
    have hdet : (uvx s).1 * (uvx s').2 = (uvx s').1 * (uvx s).2 := by
      have : |n| * |n'| * ((uvx s).1 * (uvx s').2 - (uvx s').1 * (uvx s).2) = 0 := by
        linear_combination (|n| * (uvx s').2) * r1 - (|n| * (uvx s').1) * r2
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (mul_ne_zero (abs_ne_zero.2 hn0) (abs_ne_zero.2 hn0'))
      · linarith
    have hss : s = s' := uvx_inj (by omega) (by omega) hdet
    have hab : |n'| = |n| := by
      rw [← hss] at r1 r2
      have h01 : (uvx s).1 ≠ 0 ∨ (uvx s).2 ≠ 0 := by unfold uvx; split_ifs <;> simp
      rcases h01 with h0 | h0
      · exact mul_right_cancel₀ h0 (by linarith)
      · exact mul_right_cancel₀ h0 (by linarith)
    have hsum : e₂.1 + e₃.1 = e₂'.1 + e₃'.1 := by omega
    rcases abs_eq_abs.1 hab with h4 | h4
    · left
      exact uniq_oriented hΛ hε hε0 hkΛ hlΛ hlΛ' h h' h1 h2 h3 h2' h3' hsum (by rw [hn, hn', h4])
    · right
      have h5 : m' = l := by
        refine uniq_oriented hΛ hε hε0 hkΛ hlΛ hmΛ' h (by linear_combination h') h1 h2 h3 h3' h2' (by omega) ?_
        have e : m' = -k - l' := by linear_combination h'
        have : crs k m' = -crs k l' := by rw [e]; simp only [crs, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]; ring
        rw [this, hn, hn', h4]; push_cast; ring
      rw [h5] at h'; linear_combination h' - h
  · have hc := hcne k hk l hl m hm h
    have c1 : (n₁ : ℝ) * crs k l = 0 := by
      have e : crs ((n₁ : ℂ) * k + n₂ * l) l = n₁ * crs k l := by simp only [crs]; simp; ring
      rw [← e, h0]; simp [crs]
    have c2 : (n₂ : ℝ) * crs k l = 0 := by
      have e : crs k ((n₁ : ℂ) * k + n₂ * l) = n₂ * crs k l := by simp only [crs]; simp; ring
      rw [← e, h0]; simp [crs]
    exact ⟨by exact_mod_cast (mul_eq_zero.1 c1).resolve_right hc, by exact_mod_cast (mul_eq_zero.1 c2).resolve_right hc⟩
  · obtain ⟨-, e₁, h1⟩ := hN k hk
    obtain ⟨-, e₂, h2⟩ := hN l hl
    obtain ⟨-, e₃, h3⟩ := hN m hm
    obtain ⟨-, e₄, h4⟩ := hN _ hv
    have e : ‖(n₁ : ℂ) * k + n₂ * l‖ ^ 2 = n₁ ^ 2 * ‖k‖ ^ 2 + n₂ ^ 2 * ‖l‖ ^ 2 + n₁ * n₂ * (‖m‖ ^ 2 - ‖k‖ ^ 2 - ‖l‖ ^ 2) := by
      rw [← inner_of_sum h, normsq_eq, normsq_eq, normsq_eq]; simp; ring
    rw [e] at h4
    have a1 : |(n₁ : ℝ)| ≤ 3 := by exact_mod_cast hn₁
    have a2 : |(n₂ : ℝ)| ≤ 3 := by exact_mod_cast hn₂
    have a11 : |(n₁ : ℝ) ^ 2| ≤ 9 := by rw [abs_pow]; nlinarith [abs_nonneg (n₁ : ℝ)]
    have a22 : |(n₂ : ℝ) ^ 2| ≤ 9 := by rw [abs_pow]; nlinarith [abs_nonneg (n₂ : ℝ)]
    have a12 : |(n₁ : ℝ) * n₂| ≤ 9 := by rw [abs_mul]; nlinarith [abs_nonneg (n₁ : ℝ), abs_nonneg (n₂ : ℝ)]
    set p : ℤ := n₁ ^ 2 * (1 + (e₁.1 : ℤ)) + n₂ ^ 2 * (1 + (e₂.1 : ℤ)) + n₁ * n₂ * ((1 + (e₃.1 : ℤ)) - (1 + (e₁.1 : ℤ)) - (1 + (e₂.1 : ℤ))) - (1 + (e₄.1 : ℤ)) with hp
    set r : ℤ := n₁ ^ 2 * (e₁.1 : ℤ) + n₂ ^ 2 * (e₂.1 : ℤ) + n₁ * n₂ * ((e₃.1 : ℤ) - (e₁.1 : ℤ) - (e₂.1 : ℤ)) - (e₄.1 : ℤ) with hr
    have small : |(p : ℝ) + r * √3| ≤ 46 * ε := by
      have e1 : (p : ℝ) + r * √3 = n₁ ^ 2 * (radN e₁ - ‖k‖ ^ 2) + n₂ ^ 2 * (radN e₂ - ‖l‖ ^ 2)
          + n₁ * n₂ * ((radN e₃ - ‖m‖ ^ 2) - (radN e₁ - ‖k‖ ^ 2) - (radN e₂ - ‖l‖ ^ 2))
          + (n₁ ^ 2 * ‖k‖ ^ 2 + n₂ ^ 2 * ‖l‖ ^ 2 + n₁ * n₂ * (‖m‖ ^ 2 - ‖k‖ ^ 2 - ‖l‖ ^ 2) - radN e₄) := by
        rw [hp, hr]; simp only [radN]; push_cast; ring
      rw [e1]
      have s1 : |(n₁ : ℝ) ^ 2 * (radN e₁ - ‖k‖ ^ 2)| ≤ 9 * ε := by
        rw [abs_mul, abs_sub_comm (radN e₁)]; exact mul_le_mul a11 h1 (abs_nonneg _) (by norm_num)
      have s2 : |(n₂ : ℝ) ^ 2 * (radN e₂ - ‖l‖ ^ 2)| ≤ 9 * ε := by
        rw [abs_mul, abs_sub_comm (radN e₂)]; exact mul_le_mul a22 h2 (abs_nonneg _) (by norm_num)
      have s3 : |(n₁ : ℝ) * n₂ * ((radN e₃ - ‖m‖ ^ 2) - (radN e₁ - ‖k‖ ^ 2) - (radN e₂ - ‖l‖ ^ 2))| ≤ 9 * (3 * ε) := by
        rw [abs_mul]
        refine mul_le_mul a12 ?_ (abs_nonneg _) (by norm_num)
        have t1 := abs_le.1 h1; have t2 := abs_le.1 h2; have t3 := abs_le.1 h3
        exact abs_le.2 ⟨by linarith, by linarith⟩
      refine (abs_add_le _ _).trans ?_
      have := (abs_add_three ((n₁ : ℝ) ^ 2 * (radN e₁ - ‖k‖ ^ 2)) ((n₂ : ℝ) ^ 2 * (radN e₂ - ‖l‖ ^ 2))
        ((n₁ : ℝ) * n₂ * ((radN e₃ - ‖m‖ ^ 2) - (radN e₁ - ‖k‖ ^ 2) - (radN e₂ - ‖l‖ ^ 2))))
      linarith
    have key : ∀ n₁ ∈ Finset.Icc (-3 : ℤ) 3, ∀ n₂ ∈ Finset.Icc (-3 : ℤ) 3, ∀ e₁ e₂ e₃ e₄ : Fin 2,
        |n₁ ^ 2 * (1 + (e₁.1 : ℤ)) + n₂ ^ 2 * (1 + (e₂.1 : ℤ)) + n₁ * n₂ * ((1 + (e₃.1 : ℤ)) - (1 + (e₁.1 : ℤ)) - (1 + (e₂.1 : ℤ))) - (1 + (e₄.1 : ℤ))| ≤ 100 ∧
        |n₁ ^ 2 * (e₁.1 : ℤ) + n₂ ^ 2 * (e₂.1 : ℤ) + n₁ * n₂ * ((e₃.1 : ℤ) - (e₁.1 : ℤ) - (e₂.1 : ℤ)) - (e₄.1 : ℤ)| ≤ 100 ∧
        (n₁ ^ 2 * (1 + (e₁.1 : ℤ)) + n₂ ^ 2 * (1 + (e₂.1 : ℤ)) + n₁ * n₂ * ((1 + (e₃.1 : ℤ)) - (1 + (e₁.1 : ℤ)) - (1 + (e₂.1 : ℤ))) - (1 + (e₄.1 : ℤ)) = 0 →
          n₁ ^ 2 * (e₁.1 : ℤ) + n₂ ^ 2 * (e₂.1 : ℤ) + n₁ * n₂ * ((e₃.1 : ℤ) - (e₁.1 : ℤ) - (e₂.1 : ℤ)) - (e₄.1 : ℤ) = 0 →
          (n₁, n₂) ∈ ({(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)} : Finset (ℤ × ℤ))) := by decide +kernel
    obtain ⟨c1, c2, c3⟩ := key n₁ (Finset.mem_Icc.2 (abs_le.1 hn₁)) n₂ (Finset.mem_Icc.2 (abs_le.1 hn₂)) e₁ e₂ e₃ e₄
    obtain ⟨r1, r2⟩ := norm_lb (p := p) (r := r) (B := 100) (by norm_num) (by rw [← Int.cast_abs]; exact_mod_cast hp ▸ c1) (by rw [← Int.cast_abs]; exact_mod_cast hr ▸ c2)
      (lt_of_le_of_lt small (by linarith))
    exact c3 r1 r2

end
end Dodecagonal
