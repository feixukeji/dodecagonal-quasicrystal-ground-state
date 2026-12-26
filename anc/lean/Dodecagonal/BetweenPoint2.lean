import Dodecagonal.BetweenPoint

/-! # Condition (C3) for quadruples of wave vectors -/

namespace Dodecagonal.Between
open Complex Real

/-- A zero-sum quadruple on the two circles without opposite vectors and not in one star. -/
structure Good (k₁ k₂ k₃ k₄ : ℂ) : Prop where
  h1 : k₁ ∈ Kset
  h2 : k₂ ∈ Kset
  h3 : k₃ ∈ Kset
  h4 : k₄ ∈ Kset
  sum : k₁ + k₂ + k₃ + k₄ = 0
  n2 : k₁ + k₂ ≠ 0
  n3 : k₁ + k₃ ≠ 0
  n4 : k₁ + k₄ ≠ 0
  star : ¬ (starIdx k₂ = starIdx k₁ ∧ starIdx k₃ = starIdx k₁ ∧ starIdx k₄ = starIdx k₁)

namespace Good
variable {k₁ k₂ k₃ k₄ : ℂ}

lemma swap34 (h : Good k₁ k₂ k₃ k₄) : Good k₁ k₂ k₄ k₃ :=
  ⟨h.h1, h.h2, h.h4, h.h3, by linear_combination h.sum, h.n2, h.n4, h.n3, by have := h.star; tauto⟩
lemma swap23 (h : Good k₁ k₂ k₃ k₄) : Good k₁ k₃ k₂ k₄ :=
  ⟨h.h1, h.h3, h.h2, h.h4, by linear_combination h.sum, h.n3, h.n2, h.n4, by have := h.star; tauto⟩
lemma swap12 (h : Good k₁ k₂ k₃ k₄) : Good k₂ k₁ k₃ k₄ := by
  refine ⟨h.h2, h.h1, h.h3, h.h4, by linear_combination h.sum, by rw [add_comm]; exact h.n2, ?_, ?_, ?_⟩
  · intro e; exact h.n4 (by linear_combination h.sum - e)
  · intro e; exact h.n3 (by linear_combination h.sum - e)
  · rintro ⟨a, b, c⟩; exact h.star ⟨a.symm, b.trans a.symm, c.trans a.symm⟩

lemma t_ne (h : Good k₁ k₂ k₃ k₄) : 0 < ‖k₁ + k₂‖ ^ 2 ∧ ‖k₁ + k₂‖ ^ 2 ≠ 1 ∧ ‖k₁ + k₂‖ ^ 2 ≠ 2 + √3 :=
  ⟨pow_pos (norm_pos_iff.2 h.n2) 2, fun e => h.star (one_star h.h1 h.h2 h.h3 h.h4 h.sum (Or.inl e)),
    fun e => h.star (one_star h.h1 h.h2 h.h3 h.h4 h.sum (Or.inr e))⟩
end Good

lemma conj_eq {k : ℂ} {N : ℝ} (h : ‖k‖ ^ 2 = N) : (starRingEnd ℂ) k * k = (N : ℂ) := by
  rw [conj_mul_self_of_norm, h]

lemma sum_t (k₁ k₂ k₃ : ℂ) : ‖k₁ + k₂‖ ^ 2 + ‖k₁ + k₃‖ ^ 2 + ‖k₂ + k₃‖ ^ 2 =
    ‖k₁ + k₂ + k₃‖ ^ 2 + ‖k₁‖ ^ 2 + ‖k₂‖ ^ 2 + ‖k₃‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im]; ring

/-- Three vectors of equal length: the product of the squared pair sums. -/
lemma prod_t {k₁ k₂ k₃ : ℂ} {N M : ℝ} (h1 : ‖k₁‖ ^ 2 = N) (h2 : ‖k₂‖ ^ 2 = N) (h3 : ‖k₃‖ ^ 2 = N)
    (h : ‖k₁ + k₂ + k₃‖ ^ 2 = M) (hN : 0 < N) :
    ‖k₁ + k₂‖ ^ 2 * ‖k₁ + k₃‖ ^ 2 * ‖k₂ + k₃‖ ^ 2 = N * (M - N) ^ 2 := by
  have c1 := conj_eq h1
  have c2 := conj_eq h2
  have c3 := conj_eq h3
  have c := conj_eq h
  simp only [map_add] at c
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have key : (k₁ + k₂) * (k₁ + k₃) * (k₂ + k₃) = ((M / N - 1 : ℝ) : ℂ) * (k₁ * k₂ * k₃) := by
    push_cast
    field_simp
    linear_combination (k₁ * k₂ * k₃) * c - (k₁ + k₂ + k₃) * (k₂ * k₃ * c1 + k₁ * k₃ * c2 + k₁ * k₂ * c3)
  have := congrArg (fun z => ‖z‖ ^ 2) key
  simp only [norm_mul, mul_pow, h1, h2, h3, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  rw [this]
  field_simp

/-- Pairs `k₁, k₂` of length `√N` and `k₃, k₄` of length `√M`. -/
lemma prod_t2 {k₁ k₂ k₃ k₄ : ℂ} {N M : ℝ} (h1 : ‖k₁‖ ^ 2 = N) (h2 : ‖k₂‖ ^ 2 = N) (h3 : ‖k₃‖ ^ 2 = M)
    (h4 : ‖k₄‖ ^ 2 = M) (h : k₁ + k₂ + k₃ + k₄ = 0) (h0 : k₁ + k₂ ≠ 0) :
    ‖k₁ + k₃‖ ^ 2 * ‖k₁ + k₄‖ ^ 2 = (M - N) ^ 2 := by
  have c1 := conj_eq h1
  have c2 := conj_eq h2
  have c3 := conj_eq h3
  have c4 := conj_eq h4
  have h' : (starRingEnd ℂ) k₁ + (starRingEnd ℂ) k₂ + (starRingEnd ℂ) k₃ + (starRingEnd ℂ) k₄ = 0 := by
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  have hs0 : (starRingEnd ℂ) (k₁ + k₂) ≠ 0 := (map_ne_zero _).2 h0
  have e1 : (starRingEnd ℂ) (k₁ + k₂) * (k₁ * k₂) = N * (k₁ + k₂) := by
    rw [map_add]; linear_combination k₂ * c1 + k₁ * c2
  have e2 : (starRingEnd ℂ) (k₁ + k₂) * (k₃ * k₄) = M * (k₁ + k₂) := by
    rw [map_add]; linear_combination (k₃ * k₄) * h' - k₄ * c3 - k₃ * c4 - (M : ℂ) * h
  have key : (k₁ + k₃) * (k₁ + k₄) = -(k₁ * k₂) + k₃ * k₄ := by linear_combination k₁ * h
  have e3 : (starRingEnd ℂ) (k₁ + k₂) * ((k₁ + k₃) * (k₁ + k₄)) = ((M - N : ℝ) : ℂ) * (k₁ + k₂) := by
    push_cast; rw [key]; linear_combination e2 - e1
  have := congrArg (fun z => ‖z‖ ^ 2) e3
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, RCLike.norm_conj] at this
  have h5 : 0 < ‖k₁ + k₂‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  have : ‖k₁ + k₂‖ ^ 2 * (‖k₁ + k₃‖ ^ 2 * ‖k₁ + k₄‖ ^ 2) = ‖k₁ + k₂‖ ^ 2 * (M - N) ^ 2 := by linarith
  exact mul_left_cancel₀ h5.ne' this

variable {k₁ k₂ k₃ k₄ : ℂ}

lemma sq_short {k : ℂ} (h : ‖k‖ = 1) : ‖k‖ ^ 2 = 1 := by rw [h, one_pow]
lemma sq_long {k : ℂ} (h : ‖k‖ = q) : ‖k‖ ^ 2 = 2 + √3 := by rw [h, q_sq]; rfl

lemma le_four {k l : ℂ} (h : ‖k‖ = 1) (h' : ‖l‖ = 1) : ‖k + l‖ ^ 2 ≤ 4 := by
  have h1 := norm_add_le k l
  rw [h, h'] at h1
  have h2 := norm_nonneg (k + l)
  nlinarith

lemma eq_len (h : Good k₁ k₂ k₃ k₄) (h2 : ‖k₂‖ = ‖k₁‖) (h3 : ‖k₃‖ = ‖k₁‖) (h4 : ‖k₄‖ = ‖k₁‖) : False := by
  have := prod_t2 (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) rfl (by rw [h2]) (by rw [h3]) (by rw [h4])
    h.sum h.n2
  rw [sub_self, zero_pow two_ne_zero] at this
  rcases mul_eq_zero.1 this with e | e
  · exact h.n3 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e))
  · exact h.n4 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e))

section eval
lemma sSM_eval (g : ℝ → ℝ) (P : ℝ → Prop) {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : (‖c‖ = 1 ∧ ‖d‖ = q) ∨ (‖c‖ = q ∧ ‖d‖ = 1)) (h : ‖c + d‖ = ‖a + b‖)
    (hP : ∀ t, P t ↔ TSS t ∨ TSL t) :
    g (‖a + b‖ ^ 2) * (sS a b * sM c d) = mask P g (‖a + b‖ ^ 2) := by
  simp only [sS, sM, ha, hb, hc, h, true_and, mask]
  have := hP (‖a + b‖ ^ 2)
  by_cases h1 : TSS (‖a + b‖ ^ 2) <;> by_cases h2 : TSL (‖a + b‖ ^ 2) <;> simp_all
lemma sLM_eval (g : ℝ → ℝ) (P : ℝ → Prop) {a b c d : ℂ} (ha : ‖a‖ = q) (hb : ‖b‖ = q)
    (hc : (‖c‖ = 1 ∧ ‖d‖ = q) ∨ (‖c‖ = q ∧ ‖d‖ = 1)) (h : ‖c + d‖ = ‖a + b‖)
    (hP : ∀ t, P t ↔ TLL t ∨ TSL t) :
    g (‖a + b‖ ^ 2) * (sL a b * sM c d) = mask P g (‖a + b‖ ^ 2) := by
  simp only [sL, sM, ha, hb, hc, h, true_and, mask]
  have := hP (‖a + b‖ ^ 2)
  by_cases h1 : TLL (‖a + b‖ ^ 2) <;> by_cases h2 : TSL (‖a + b‖ ^ 2) <;> simp_all
lemma sSL_eval (g : ℝ → ℝ) (P : ℝ → Prop) {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = q) (hd : ‖d‖ = q) (h : ‖c + d‖ = ‖a + b‖) (hP : ∀ t, P t ↔ TSS t ∨ TLL t) :
    g (‖a + b‖ ^ 2) * (sS a b * sL c d) = mask P g (‖a + b‖ ^ 2) := by
  simp only [sL, sS, ha, hb, hc, hd, h, true_and, mask]
  have := hP (‖a + b‖ ^ 2)
  by_cases h1 : TSS (‖a + b‖ ^ 2) <;> by_cases h2 : TLL (‖a + b‖ ^ 2) <;> simp_all
lemma sMM_eval (g : ℝ → ℝ) {a b c d : ℂ} (ha : (‖a‖ = 1 ∧ ‖b‖ = q) ∨ (‖a‖ = q ∧ ‖b‖ = 1))
    (hc : (‖c‖ = 1 ∧ ‖d‖ = q) ∨ (‖c‖ = q ∧ ‖d‖ = 1)) (h : ‖c + d‖ = ‖a + b‖) :
    g (‖a + b‖ ^ 2) * (sM a b * sM c d) = mask TSL g (‖a + b‖ ^ 2) := by
  simp only [sM, ha, hc, h, true_and, mask]
  by_cases h2 : TSL (‖a + b‖ ^ 2) <;> simp_all

lemma sS_zero {k l : ℂ} (h : ‖k‖ = q ∨ ‖l‖ = q) : sS k l = 0 := by
  have hq := q_ne_one
  apply if_neg; rintro ⟨a, b, -⟩
  rcases h with h | h
  · exact hq (h.symm.trans a)
  · exact hq (h.symm.trans b)
lemma sL_zero {k l : ℂ} (h : ‖k‖ = 1 ∨ ‖l‖ = 1) : sL k l = 0 := by
  have hq := q_ne_one
  apply if_neg; rintro ⟨a, b, -⟩
  rcases h with h | h
  · exact hq (a.symm.trans h)
  · exact hq (b.symm.trans h)
lemma sM_zero {k l : ℂ} (h : ‖k‖ = ‖l‖) : sM k l = 0 := by
  have hq := q_ne_one
  apply if_neg; rintro ⟨⟨a, b⟩ | ⟨a, b⟩, -⟩
  · exact hq (b.symm.trans (h.symm.trans a))
  · exact hq (a.symm.trans (h.trans b))
end eval

lemma norm_pair (h : k₁ + k₂ + k₃ + k₄ = 0) : ‖k₃ + k₄‖ = ‖k₁ + k₂‖ := by
  rw [← norm_neg]; congr 1; linear_combination -h

/-- Short, short | short, long. -/
lemma vv_SSSL (h : Good k₁ k₂ k₃ k₄) (a : ‖k₁‖ = 1) (b : ‖k₂‖ = 1)
    (cd : (‖k₃‖ = 1 ∧ ‖k₄‖ = q) ∨ (‖k₃‖ = q ∧ ‖k₄‖ = 1)) : vv k₁ k₂ k₃ k₄ = mA (‖k₁ + k₂‖ ^ 2) := by
  rw [mA, ← sSM_eval fA _ a b cd (norm_pair h.sum) (fun t => Iff.rfl), vv, if_neg h.n2, ww,
    sL_zero (Or.inl a), sM_zero (k := k₁) (l := k₂) (by rw [a, b]),
    sS_zero (k := k₃) (l := k₄) (by rcases cd with h | h; exacts [Or.inr h.2, Or.inl h.1]),
    sL_zero (k := k₃) (l := k₄) (by rcases cd with h | h; exacts [Or.inl h.1, Or.inr h.2])]
  ring

lemma vv_LLSL (h : Good k₁ k₂ k₃ k₄) (a : ‖k₁‖ = q) (b : ‖k₂‖ = q)
    (cd : (‖k₃‖ = 1 ∧ ‖k₄‖ = q) ∨ (‖k₃‖ = q ∧ ‖k₄‖ = 1)) : vv k₁ k₂ k₃ k₄ = mB (‖k₁ + k₂‖ ^ 2) := by
  rw [mB, ← sLM_eval fB _ a b cd (norm_pair h.sum) (fun t => Iff.rfl), vv, if_neg h.n2, ww,
    sS_zero (Or.inl a), sM_zero (k := k₁) (l := k₂) (by rw [a, b]),
    sL_zero (k := k₃) (l := k₄) (by rcases cd with h | h; exacts [Or.inl h.1, Or.inr h.2]),
    sS_zero (k := k₃) (l := k₄) (by rcases cd with h | h; exacts [Or.inr h.2, Or.inl h.1])]
  ring

lemma vv_SSLL (h : Good k₁ k₂ k₃ k₄) (a : ‖k₁‖ = 1) (b : ‖k₂‖ = 1)
    (c : ‖k₃‖ = q) (d : ‖k₄‖ = q) : vv k₁ k₂ k₃ k₄ = mC (‖k₁ + k₂‖ ^ 2) := by
  rw [mC, ← sSL_eval fC _ a b c d (norm_pair h.sum) (fun t => Iff.rfl), vv, if_neg h.n2, ww,
    sL_zero (Or.inl a), sM_zero (k := k₁) (l := k₂) (by rw [a, b]),
    sS_zero (k := k₃) (l := k₄) (Or.inl c), sM_zero (k := k₃) (l := k₄) (by rw [c, d])]
  ring

lemma vv_SLSL (h : Good k₁ k₂ k₃ k₄) (ab : (‖k₁‖ = 1 ∧ ‖k₂‖ = q) ∨ (‖k₁‖ = q ∧ ‖k₂‖ = 1))
    (cd : (‖k₃‖ = 1 ∧ ‖k₄‖ = q) ∨ (‖k₃‖ = q ∧ ‖k₄‖ = 1)) : vv k₁ k₂ k₃ k₄ = mD (‖k₁ + k₂‖ ^ 2) := by
  have hO : ¬ Opp k₁ k₂ k₃ k₄ := by
    rintro (⟨e, -⟩ | ⟨-, e⟩)
    · exact h.n3 (by rw [e]; ring)
    · exact h.n4 (by rw [e]; ring)
  rw [mD, ← sMM_eval fD ab cd (norm_pair h.sum), vv, if_neg h.n2, ww, if_neg hO,
    sL_zero (k := k₁) (l := k₂) (by rcases ab with h | h; exacts [Or.inl h.1, Or.inr h.2]),
    sS_zero (k := k₁) (l := k₂) (by rcases ab with h | h; exacts [Or.inr h.2, Or.inl h.1]),
    sL_zero (k := k₃) (l := k₄) (by rcases cd with h | h; exacts [Or.inl h.1, Or.inr h.2]),
    sS_zero (k := k₃) (l := k₄) (by rcases cd with h | h; exacts [Or.inr h.2, Or.inl h.1])]
  ring

lemma sum_t4 (h : k₁ + k₂ + k₃ + k₄ = 0) : ‖k₁ + k₂‖ ^ 2 + ‖k₁ + k₃‖ ^ 2 + ‖k₁ + k₄‖ ^ 2 =
    ‖k₁‖ ^ 2 + ‖k₂‖ ^ 2 + ‖k₃‖ ^ 2 + ‖k₄‖ ^ 2 := by
  have e : k₄ = -(k₁ + k₂ + k₃) := by linear_combination h
  subst e
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im, neg_re, neg_im]; ring

lemma VV_SSSL (h : Good k₁ k₂ k₃ k₄) (a : ‖k₁‖ = 1) (b : ‖k₂‖ = 1) (c : ‖k₃‖ = 1) (d : ‖k₄‖ = q) :
    VV k₁ k₂ k₃ k₄ = 3 := by
  have hs := sum_t4 h.sum
  have h23 : ‖k₂ + k₃‖ = ‖k₁ + k₄‖ := norm_pair (by linear_combination h.sum)
  have h4 : ‖k₁ + k₂ + k₃‖ ^ 2 = 2 + √3 := by
    rw [← sq_long d, ← norm_neg k₄]; congr 2; linear_combination h.sum
  have hp := prod_t (sq_short a) (sq_short b) (sq_short c) h4 one_pos
  have g3 := h.swap23
  have g4 := h.swap34.swap23
  have e4 : vv k₁ k₄ k₂ k₃ = mA (‖k₁ + k₄‖ ^ 2) := by
    have g : Good k₂ k₃ k₁ k₄ := h.swap12.swap23
    rw [← vv_pairs (k₁ := k₁) (k₂ := k₄) (k₃ := k₂) (k₄ := k₃) (by linear_combination h.sum),
      vv_SSSL g b c (Or.inl ⟨a, d⟩), h23]
  rw [VV, vv_SSSL h a b (Or.inl ⟨c, d⟩), vv_SSSL g3 a c (Or.inl ⟨b, d⟩), e4]
  rw [sq_short a, sq_short b, sq_short c, sq_long d] at hs
  rw [h23] at hp
  obtain ⟨p1, o1, q1⟩ := h.t_ne
  obtain ⟨p2, o2, q2⟩ := g3.t_ne
  obtain ⟨p3, o3, q3⟩ := g4.t_ne
  exact c3A p1 p2 p3 (le_four a b) (le_four a c) (h23 ▸ le_four b c) o1 o2 o3 q1 q2 q3 (by linarith)
    (by rw [hp]; linear_combination s3sq)

lemma VV_LLLS (h : Good k₁ k₂ k₃ k₄) (a : ‖k₁‖ = q) (b : ‖k₂‖ = q) (c : ‖k₃‖ = q) (d : ‖k₄‖ = 1) :
    VV k₁ k₂ k₃ k₄ = 3 := by
  have hs := sum_t4 h.sum
  have h23 : ‖k₂ + k₃‖ = ‖k₁ + k₄‖ := norm_pair (by linear_combination h.sum)
  have h4 : ‖k₁ + k₂ + k₃‖ ^ 2 = 1 := by
    rw [← sq_short d, ← norm_neg k₄]; congr 2; linear_combination h.sum
  have hp := prod_t (sq_long a) (sq_long b) (sq_long c) h4 (by positivity)
  have g3 := h.swap23
  have g4 := h.swap34.swap23
  have e4 : vv k₁ k₄ k₂ k₃ = mB (‖k₁ + k₄‖ ^ 2) := by
    have g : Good k₂ k₃ k₁ k₄ := h.swap12.swap23
    rw [← vv_pairs (k₁ := k₁) (k₂ := k₄) (k₃ := k₂) (k₄ := k₃) (by linear_combination h.sum),
      vv_LLSL g b c (Or.inr ⟨a, d⟩), h23]
  rw [VV, vv_LLSL h a b (Or.inr ⟨c, d⟩), vv_LLSL g3 a c (Or.inr ⟨b, d⟩), e4]
  rw [sq_long a, sq_long b, sq_long c, sq_short d] at hs
  rw [h23] at hp
  obtain ⟨p1, o1, q1⟩ := h.t_ne
  obtain ⟨p2, o2, q2⟩ := g3.t_ne
  obtain ⟨p3, o3, q3⟩ := g4.t_ne
  exact c3B p1 p2 p3 o1 o2 o3 q1 q2 q3 (by linarith)
    (by rw [hp]; linear_combination (4 + √3) * s3sq)

lemma VV_SSLL (h : Good k₁ k₂ k₃ k₄) (a : ‖k₁‖ = 1) (b : ‖k₂‖ = 1) (c : ‖k₃‖ = q) (d : ‖k₄‖ = q) :
    VV k₁ k₂ k₃ k₄ = 3 := by
  have hs := sum_t4 h.sum
  have hp := prod_t2 (sq_short a) (sq_short b) (sq_long c) (sq_long d) h.sum h.n2
  have g3 := h.swap23
  have g4 := h.swap34.swap23
  have g4' := g4.swap34
  rw [VV, vv_SSLL h a b c d, vv_SLSL g3 (Or.inl ⟨a, c⟩) (Or.inl ⟨b, d⟩),
    vv_SLSL g4 (Or.inl ⟨a, d⟩) (Or.inl ⟨b, c⟩)]
  rw [sq_short a, sq_short b, sq_long c, sq_long d] at hs
  obtain ⟨p1, o1, q1⟩ := h.t_ne
  obtain ⟨p2, o2, q2⟩ := g3.t_ne
  obtain ⟨p3, o3, q3⟩ := g4.t_ne
  exact c3CD p2 p3 (le_four a b) o1 o2 o3 q1 q2 q3 (by linarith)
    (by rw [hp]; linear_combination s3sq)

/-- **Condition (C3)**. -/
theorem VV_good (h : Good k₁ k₂ k₃ k₄) : VV k₁ k₂ k₃ k₄ = 3 := by
  have s12 : VV k₂ k₁ k₃ k₄ = VV k₁ k₂ k₃ k₄ := VV_swap12 h.sum
  rcases mem_K_iff.1 h.h1 with a | a <;> rcases mem_K_iff.1 h.h2 with b | b <;>
    rcases mem_K_iff.1 h.h3 with c | c <;> rcases mem_K_iff.1 h.h4 with d | d
  · exact (eq_len h (by rw [a, b]) (by rw [a, c]) (by rw [a, d])).elim
  · exact VV_SSSL h a b c d
  · rw [← VV_swap34]; exact VV_SSSL h.swap34 a b d c
  · exact VV_SSLL h a b c d
  · rw [← VV_swap23, ← VV_swap34]; exact VV_SSSL h.swap23.swap34 a c d b
  · rw [← VV_swap23]; exact VV_SSLL h.swap23 a c b d
  · rw [← VV_swap34, ← VV_swap23]; exact VV_SSLL h.swap34.swap23 a d b c
  · rw [← VV_swap12 h.sum, ← VV_swap23, ← VV_swap34]
    exact VV_LLLS h.swap12.swap23.swap34 b c d a
  · rw [← VV_swap12 h.sum, ← VV_swap23, ← VV_swap34]
    exact VV_SSSL h.swap12.swap23.swap34 b c d a
  · rw [← VV_swap12 h.sum, ← VV_swap23]; exact VV_SSLL h.swap12.swap23 b c a d
  · rw [← VV_swap12 h.sum, ← VV_swap34, ← VV_swap23]; exact VV_SSLL h.swap12.swap34.swap23 b d a c
  · rw [← VV_swap23, ← VV_swap34]; exact VV_LLLS h.swap23.swap34 a c d b
  · have g := h.swap23.swap12.swap34.swap23
    rw [← VV_swap23, ← VV_swap12 h.swap23.sum, ← VV_swap34, ← VV_swap23]
    exact VV_SSLL g c d a b
  · rw [← VV_swap34]; exact VV_LLLS h.swap34 a b d c
  · exact VV_LLLS h a b c d
  · exact (eq_len h (by rw [a, b]) (by rw [a, c]) (by rw [a, d])).elim

end Dodecagonal.Between
