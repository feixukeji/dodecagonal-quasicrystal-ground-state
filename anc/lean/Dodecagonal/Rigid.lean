import Dodecagonal.Basic

/-!
# Stars and rigidity (Lemma 2.1 of the paper)

`starIdx k` is a complete invariant of the star `e^{iθ} D` containing `k ∈ K`.
-/

open Complex Finset

namespace Dodecagonal

/-- Squared modulus on `ℤ[ζ]`: `|v|² = A + B √3` with integer forms `A`, `B`. -/
def formA (v : IV) : ℤ :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 + v.1 * v.2.2.1 + v.2.1 * v.2.2.2
def formB (v : IV) : ℤ := v.1 * v.2.1 + v.2.1 * v.2.2.1 + v.2.2.1 * v.2.2.2

lemma norm_sq_toC (v : IV) : ‖toC v‖ ^ 2 = formA v + formB v * √3 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, toC_re, toC_im]
  simp only [formA, formB]; push_cast
  linear_combination ((v.2.1 : ℝ) ^ 2 / 4 + (v.2.2.1 : ℝ) ^ 2 / 4) * sqrt3_sq

lemma formA_formB_unique {v : IV} {m n : ℤ} (h : ‖toC v‖ ^ 2 = m + n * √3) :
    formA v = m ∧ formB v = n := by
  rw [norm_sq_toC] at h
  have := int_sqrt3 (m := formA v - m) (n := formB v - n) (by push_cast; linarith)
  omega

lemma small_of_formA {v : IV} (h : formA v ≤ 2) :
    v.1 ∈ Icc (-1 : ℤ) 1 ∧ v.2.1 ∈ Icc (-1 : ℤ) 1 ∧ v.2.2.1 ∈ Icc (-1 : ℤ) 1 ∧
      v.2.2.2 ∈ Icc (-1 : ℤ) 1 := by
  obtain ⟨a, b, c, d⟩ := v
  simp only [formA] at h
  simp only [mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> by_contra hh <;> push Not at hh
  · nlinarith [sq_nonneg (a + 2 * c), sq_nonneg (b + 2 * d), sq_nonneg b, sq_nonneg (b+d), sq_nonneg d]
  · nlinarith [sq_nonneg (a + 2 * c), sq_nonneg (b + 2 * d), sq_nonneg b, sq_nonneg (b+d), sq_nonneg d]
  · nlinarith [sq_nonneg (b + 2 * d), sq_nonneg (a + 2 * c), sq_nonneg a, sq_nonneg (a+c), sq_nonneg c]
  · nlinarith [sq_nonneg (b + 2 * d), sq_nonneg (a + 2 * c), sq_nonneg a, sq_nonneg (a+c), sq_nonneg c]
  · nlinarith [sq_nonneg (c + 2 * a), sq_nonneg (b + 2 * d), sq_nonneg b, sq_nonneg (b+d), sq_nonneg d]
  · nlinarith [sq_nonneg (c + 2 * a), sq_nonneg (b + 2 * d), sq_nonneg b, sq_nonneg (b+d), sq_nonneg d]
  · nlinarith [sq_nonneg (d + 2 * b), sq_nonneg (a + 2 * c), sq_nonneg a, sq_nonneg (a+c), sq_nonneg c]
  · nlinarith [sq_nonneg (d + 2 * b), sq_nonneg (a + 2 * c), sq_nonneg a, sq_nonneg (a+c), sq_nonneg c]

lemma enum_D : ∀ a ∈ Icc (-1 : ℤ) 1, ∀ b ∈ Icc (-1 : ℤ) 1, ∀ c ∈ Icc (-1 : ℤ) 1,
    ∀ d ∈ Icc (-1 : ℤ) 1,
    ((formA (a, b, c, d) = 1 ∧ formB (a, b, c, d) = 0) ∨
      (formA (a, b, c, d) = 2 ∧ formB (a, b, c, d) = 1)) →
    ∃ i, Dvec i = (a, b, c, d) := by
  decide +kernel

/-- **Lemma 2.1 (i)**: an element of `ℤ[ζ]` of modulus `1` or `q` belongs to `D`. -/
theorem rigid_i {v : IV} (h : toC v ∈ Kset) : ∃ i, Dc i = toC v := by
  have key : (formA v = 1 ∧ formB v = 0) ∨ (formA v = 2 ∧ formB v = 1) := by
    rcases h with h | h
    · left; exact formA_formB_unique (m := 1) (n := 0) (by rw [h]; simp)
    · right; exact formA_formB_unique (m := 2) (n := 1) (by rw [h, q_sq]; simp [Q])
  have hs := small_of_formA (v := v) (by omega)
  obtain ⟨i, hi⟩ := enum_D v.1 hs.1 v.2.1 hs.2.1 v.2.2.1 hs.2.2.1 v.2.2.2 hs.2.2.2 key
  exact ⟨i, by rw [Dc, hi]⟩

lemma one_add_ζ_sq : (1 + ζ) ^ 2 = (Q : ℂ) * ζ := by
  have h := sqrt3_sq
  rw [pow_two]
  apply Complex.ext <;> simp [ζ, Q, Complex.mul_re, Complex.mul_im] <;> nlinarith

lemma one_add_ζ_pow12 : (1 + ζ) ^ 12 = -(Q : ℂ) ^ 6 := by
  rw [show (1 + ζ) ^ 12 = ((1 + ζ) ^ 2) ^ 6 by ring, one_add_ζ_sq, mul_pow, ζ_pow_six]; ring

/-- The star index: constant on stars, and separating different stars. -/
noncomputable def starIdx (k : ℂ) : ℂ := if ‖k‖ = 1 then k ^ 12 else -(k ^ 12 / (Q : ℂ) ^ 6)

lemma starIdx_short {k : ℂ} (h : ‖k‖ = 1) : starIdx k = k ^ 12 := by simp [starIdx, h]
lemma starIdx_long {k : ℂ} (h : ‖k‖ = q) : starIdx k = -(k ^ 12 / (Q : ℂ) ^ 6) := by
  simp [starIdx, h, q_ne_one]

lemma Qc_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast Q_pos.ne'

lemma starIdx_mul_Dc {u : ℂ} (hu : ‖u‖ = 1) (i : Fin 24) : starIdx (u * Dc i) = u ^ 12 := by
  have hQ := Qc_ne
  by_cases h : i.1 < 12
  · rw [starIdx_short (by rw [norm_mul, hu, norm_Dc_short i h, one_mul]), Dc_short i h, mul_pow,
      ← pow_mul, mul_comm i.1 12, pow_mul, ζ_pow_twelve, one_pow, mul_one]
  · rw [starIdx_long (by rw [norm_mul, hu, norm_Dc_long i h, one_mul]), Dc_long i h, mul_pow,
      mul_pow, ← pow_mul, mul_comm _ 12, pow_mul, ζ_pow_twelve, one_pow, one_mul, one_add_ζ_pow12]
    field_simp

lemma isPrimitiveRoot_ζ : IsPrimitiveRoot ζ 12 := by
  have h := Complex.isPrimitiveRoot_exp 12 (by norm_num)
  have e : ζ = Complex.exp (2 * Real.pi * I / (12 : ℕ)) := by
    rw [ζ_eq_exp]; congr 1; push_cast; ring
  rw [e]; exact h

lemma pow12_eq {u v : ℂ} (hu : u ≠ 0) (h : v ^ 12 = u ^ 12) :
    ∃ j : ℕ, j < 12 ∧ v = u * ζ ^ j := by
  have h1 : (v / u) ^ 12 = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hu)]
  obtain ⟨j, hj, e⟩ := isPrimitiveRoot_ζ.eq_pow_of_pow_eq_one h1
  exact ⟨j, hj, by rw [e]; field_simp⟩

/-- Every `k ∈ K` whose star index is `u ^ 12` lies in the star `u D`. -/
lemma mem_star {k u : ℂ} (hk : k ∈ Kset) (hu : ‖u‖ = 1) (h : starIdx k = u ^ 12) :
    ∃ i, k = u * Dc i := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hQ := Qc_ne
  rcases hk with hk | hk
  · rw [starIdx_short hk] at h
    obtain ⟨j, hj, e⟩ := pow12_eq hu0 h
    exact ⟨⟨j, by omega⟩, by rw [Dc_short _ (by simpa using hj)]; exact e⟩
  · rw [starIdx_long hk] at h
    have h2 : k ^ 12 = (u * (1 + ζ)) ^ 12 := by
      rw [mul_pow, one_add_ζ_pow12, ← h]; field_simp
    obtain ⟨j, hj, e⟩ := pow12_eq (mul_ne_zero hu0 one_add_ζ_ne_zero) h2
    refine ⟨⟨j + 12, by omega⟩, ?_⟩
    rw [Dc_long _ (by simp)]
    simp only [Nat.add_sub_cancel]
    rw [e]; ring

/-- Every `k ∈ K` lies in a star. -/
lemma exists_star {k : ℂ} (hk : k ∈ Kset) : ∃ u : ℂ, ‖u‖ = 1 ∧ starIdx k = u ^ 12 := by
  have hQ := Qc_ne
  rcases hk with hk | hk
  · exact ⟨k, hk, starIdx_short hk⟩
  · refine ⟨k / (1 + ζ), ?_, ?_⟩
    · rw [norm_div, hk, norm_one_add_ζ, div_self q_pos.ne']
    · rw [starIdx_long hk, div_pow, one_add_ζ_pow12]; field_simp

lemma starIdx_neg {k : ℂ} : starIdx (-k) = starIdx k := by
  have : (-k) ^ 12 = k ^ 12 := Even.neg_pow (by decide) k
  simp [starIdx, this]

/-- Unit complex numbers: `conj w = 1 / w`. -/
lemma conj_mul_self_of_norm {k : ℂ} : (starRingEnd ℂ) k * k = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_conj_mul_self]

/-- The two-vector relation: `|k|² |l|² + ... ` in multiplicative form.  If `|k| = |l| = ρ` and
`|k + l|² = ρ² (2 + c)`, then `l² + k² = c k l`. -/
lemma pair_relation {k l : ℂ} {R c : ℝ} (hR : R ≠ 0) (hk : ‖k‖ ^ 2 = R) (hl : ‖l‖ ^ 2 = R)
    (h : ‖k + l‖ ^ 2 = R * (2 + c)) : l ^ 2 + k ^ 2 = (c : ℂ) * (k * l) := by
  have e1 := conj_mul_self_of_norm (k := k)
  have e2 := conj_mul_self_of_norm (k := l)
  have e3 := conj_mul_self_of_norm (k := k + l)
  rw [hk] at e1; rw [hl] at e2; rw [h, map_add] at e3
  push_cast at e3
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  apply mul_left_cancel₀ hR'
  linear_combination (-(l * (k+l))) * e1 - k * (k+l) * e2 + k * l * e3

lemma pow_six_of_rel {w k : ℂ} {c : ℝ} (hc : c ^ 2 = 3) (h : w ^ 2 + k ^ 2 = (c : ℂ) * (k * w)) :
    w ^ 6 = -k ^ 6 := by
  have hc' : (c : ℂ) ^ 2 = 3 := by exact_mod_cast hc
  linear_combination (w ^ 4 - k ^ 2 * w ^ 2 + k ^ 4) * h
    + (c : ℂ) * k * w * ((w ^ 2 + k ^ 2 + c * (k * w)) * h + k ^ 2 * w ^ 2 * hc')

lemma pow_three_of_rel {w k : ℂ} (h : w ^ 2 + k ^ 2 = ((-1 : ℝ) : ℂ) * (k * w)) :
    w ^ 3 = k ^ 3 := by
  push_cast at h
  linear_combination (w - k) * h

lemma sqrt3_sq' : √3 ^ 2 = (3 : ℝ) := by rw [pow_two]; exact sqrt3_sq

/-- Two short vectors with long sum. -/
lemma star_SSL {k l m : ℂ} (hk : ‖k‖ = 1) (hl : ‖l‖ = 1) (hm : ‖m‖ = q) (h : k + l + m = 0) :
    starIdx l = starIdx k ∧ starIdx m = starIdx k := by
  have hQ := Qc_ne
  have hm' : m = -(k + l) := by linear_combination h
  have hs : ‖k + l‖ ^ 2 = 1 * (2 + √3) := by
    rw [← norm_neg, ← hm', hm, q_sq, one_mul]; rfl
  have r := pair_relation one_ne_zero (by rw [hk]; norm_num) (by rw [hl]; norm_num) hs
  have r6 := pow_six_of_rel sqrt3_sq' r
  have e : m ^ 2 = Q * (k * l) := by
    rw [hm']; unfold Q; push_cast; linear_combination r
  rw [starIdx_short hk, starIdx_short hl, starIdx_long hm]
  constructor
  · linear_combination (l ^ 6 - k ^ 6) * r6
  · have : m ^ 12 = -(Q : ℂ) ^ 6 * k ^ 12 := by
      calc m ^ 12 = (m ^ 2) ^ 6 := by ring
        _ = Q ^ 6 * k ^ 6 * l ^ 6 := by rw [e]; ring
        _ = _ := by rw [r6]; ring
    rw [this]; field_simp

/-- Two long vectors with short sum. -/
lemma star_LLS {k l m : ℂ} (hk : ‖k‖ = q) (hl : ‖l‖ = q) (hm : ‖m‖ = 1) (h : k + l + m = 0) :
    starIdx l = starIdx k ∧ starIdx m = starIdx k := by
  have hQ := Qc_ne
  have hm' : m = -(k + l) := by linear_combination h
  have hc : Q * (2 + -√3) = 1 := by unfold Q; linear_combination -sqrt3_sq
  have hs : ‖k + l‖ ^ 2 = Q * (2 + -√3) := by
    rw [← norm_neg, ← hm', hm, hc]; norm_num
  have r := pair_relation Q_pos.ne' (by rw [hk, q_sq]) (by rw [hl, q_sq]) hs
  have r6 := pow_six_of_rel (by rw [neg_sq]; exact sqrt3_sq') r
  have hc' : (Q : ℂ) * (2 + -(√3 : ℝ)) = 1 := by exact_mod_cast hc
  have e : Q * m ^ 2 = (k * l) := by
    rw [hm']; push_cast at r; linear_combination Q * r + (k * l) * hc'
  rw [starIdx_long hk, starIdx_long hl, starIdx_short hm]
  constructor
  · have : l ^ 12 = k ^ 12 := by linear_combination (l ^ 6 - k ^ 6) * r6
    rw [this]
  · have : (Q : ℂ) ^ 6 * m ^ 12 = -k ^ 12 := by
      calc (Q : ℂ) ^ 6 * m ^ 12 = (Q * m ^ 2) ^ 6 := by ring
        _ = k ^ 6 * l ^ 6 := by rw [e]; ring
        _ = _ := by rw [r6]; ring
    field_simp
    linear_combination this

/-- Three vectors of equal length. -/
lemma star_eq {ρ : ℝ} {k l m : ℂ} (hρ : 0 < ρ) (hk : ‖k‖ = ρ) (hl : ‖l‖ = ρ) (hm : ‖m‖ = ρ)
    (h : k + l + m = 0) : starIdx l = starIdx k := by
  have hm' : m = -(k + l) := by linear_combination h
  have hs : ‖k + l‖ ^ 2 = ρ ^ 2 * (2 + -1) := by
    rw [← norm_neg, ← hm', hm]; ring
  have r := pair_relation (by positivity) (by rw [hk]) (by rw [hl]) hs
  have r3 := pow_three_of_rel r
  have : l ^ 12 = k ^ 12 := by
    calc l ^ 12 = (l ^ 3) ^ 4 := by ring
      _ = _ := by rw [r3]; ring
  simp only [starIdx, hk, hl, this]

/-- **Lemma 2.1 (ii)**: a zero-sum triple in `K` lies in one star. -/
theorem rigid_ii {k l m : ℂ} (hk : k ∈ Kset) (hl : l ∈ Kset) (hm : m ∈ Kset)
    (h : k + l + m = 0) : starIdx l = starIdx k ∧ starIdx m = starIdx k := by
  have h2 : k + m + l = 0 := by linear_combination h
  have h3 : l + m + k = 0 := by linear_combination h
  rcases hk with hk | hk <;> rcases hl with hl | hl <;> rcases hm with hm | hm
  · exact ⟨star_eq one_pos hk hl hm h, star_eq one_pos hk hm hl h2⟩
  · exact star_SSL hk hl hm h
  · exact (star_SSL hk hm hl h2).symm
  · have := star_LLS hl hm hk h3
    exact ⟨this.2.symm, this.1.trans this.2.symm⟩
  · have := star_SSL hl hm hk h3
    exact ⟨this.2.symm, this.1.trans this.2.symm⟩
  · exact (star_LLS hk hm hl h2).symm
  · exact star_LLS hk hl hm h
  · exact ⟨star_eq q_pos hk hl hm h, star_eq q_pos hk hm hl h2⟩

/-- **Lemma 2.1 (iii)**: if three vectors of a zero-sum quadruple in `K` lie in one star, then
so does the fourth. -/
theorem rigid_iii {k₁ k₂ k₃ k₄ : ℂ} (h1 : k₁ ∈ Kset) (h2 : k₂ ∈ Kset) (h3 : k₃ ∈ Kset)
    (h4 : k₄ ∈ Kset) (h : k₁ + k₂ + k₃ + k₄ = 0) (h12 : starIdx k₂ = starIdx k₁)
    (h13 : starIdx k₃ = starIdx k₁) : starIdx k₄ = starIdx k₁ := by
  obtain ⟨u, hu, e⟩ := exists_star h1
  obtain ⟨i1, e1⟩ := mem_star h1 hu e
  obtain ⟨i2, e2⟩ := mem_star h2 hu (h12.trans e)
  obtain ⟨i3, e3⟩ := mem_star h3 hu (h13.trans e)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have e4 : k₄ = u * toC (-(Dvec i1 + Dvec i2 + Dvec i3)) := by
    rw [toC_neg, toC_add, toC_add]
    simp only [Dc] at e1 e2 e3
    linear_combination h - e1 - e2 - e3
  have : toC (-(Dvec i1 + Dvec i2 + Dvec i3)) ∈ Kset := by
    have h4' := h4
    rw [e4] at h4'
    simpa [Kset, norm_mul, hu] using h4'
  obtain ⟨i4, e5⟩ := rigid_i this
  rw [e4, ← e5, starIdx_mul_Dc hu, e]

end Dodecagonal
