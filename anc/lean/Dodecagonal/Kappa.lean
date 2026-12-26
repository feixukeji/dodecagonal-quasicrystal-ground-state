import Dodecagonal.Between

/-! # Proposition 4.3: the best constant in Theorem 4.1 is at most `3/2` -/

namespace Dodecagonal.Kappa
open Finset Complex

/-- integer coordinates of the six wave vectors `±e, ±k, ±k'`, `k' = k + 2e` -/
def pv : Fin 6 → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1), (0, -1), (2, 1), (-2, -1)]
/-- signs of the amplitudes -/
def cf : Fin 6 → ℤ := ![1, 1, 1, 1, -1, -1]
/-- degrees of the amplitudes in `ε` -/
def dg : Fin 6 → ℕ := ![0, 0, 1, 1, 1, 1]
def ng : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
def cl : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

noncomputable def y0 : ℝ := √((4 + 6 * √3) / 16)
/-- the unit vector `k` -/
noncomputable def k0 : ℂ := ⟨(√3 - 3) / 4, y0⟩
noncomputable def w (i : Fin 6) : ℂ := (pv i).1 + (pv i).2 * k0

lemma y0_sq : y0 ^ 2 = (4 + 6 * √3) / 16 := Real.sq_sqrt (by have := sqrt3_pos; positivity)
lemma y0_pos : 0 < y0 := Real.sqrt_pos.2 (by have := sqrt3_pos; positivity)

lemma comb_zero {m n : ℤ} (h : (m : ℂ) + n * k0 = 0) : m = 0 ∧ n = 0 := by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp only [add_im, intCast_im, mul_im, intCast_re, zero_im, zero_mul, add_zero, zero_add, k0] at h1
  simp only [add_re, intCast_re, mul_re, intCast_im, zero_re, zero_mul, sub_zero] at h2
  have h3 : (n : ℝ) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h y0_pos.ne'
  rw [h3, zero_mul, add_zero] at h2
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩

lemma w_inj : Function.Injective w := by
  intro i j h
  have h1 : (((pv i).1 - (pv j).1 : ℤ) : ℂ) + ((pv i).2 - (pv j).2 : ℤ) * k0 = 0 := by
    have : w i - w j = 0 := sub_eq_zero.2 h
    rw [w, w] at this
    push_cast; linear_combination this
  obtain ⟨h2, h3⟩ := comb_zero h1
  have key : ∀ i j : Fin 6, (pv i).1 - (pv j).1 = 0 → (pv i).2 - (pv j).2 = 0 → i = j := by decide
  exact key i j h2 h3
lemma w_ng (i : Fin 6) : w (ng i) = -w i := by
  have h1 : ∀ i, pv (ng i) = -pv i := by decide
  rw [w, w, h1]; simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring
lemma w_sum (i j l m : Fin 6) : w i + w j + w l + w m = 0 ↔ pv i + pv j + pv l + pv m = 0 := by
  have e : w i + w j + w l + w m = ((pv i + pv j + pv l + pv m).1 : ℂ) + ((pv i + pv j + pv l + pv m).2 : ℤ) * k0 := by
    simp only [w, Prod.fst_add, Prod.snd_add]; push_cast; ring
  rw [e]
  constructor
  · intro h; exact Prod.ext (comb_zero h).1 (comb_zero h).2
  · intro h; rw [h]; simp

/-- the amplitudes -/
noncomputable def av (ε : ℝ) (i : Fin 6) : ℝ := cf i * ε ^ dg i
noncomputable def a (ε : ℝ) (k : ℂ) : ℂ := ∑ i, if w i = k then ((av ε i : ℝ) : ℂ) else 0
noncomputable def T (I : Finset (Fin 6)) : Finset ℂ := I.image w

lemma a_w (ε : ℝ) (i : Fin 6) : a ε (w i) = (av ε i : ℂ) := by
  rw [a, sum_eq_single i (fun j _ hj => if_neg fun h => hj (w_inj h)) (fun h => absurd (mem_univ i) h), if_pos rfl]

lemma trig (ε : ℝ) : IsTrig (T univ) (a ε) where
  neg_mem k hk := by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hk
    exact mem_image.2 ⟨ng i, mem_univ _, w_ng i⟩
  conj k := by
    have h1 : ∀ i, ng (ng i) = i := by decide
    have h2 : ∀ i, cf (ng i) = cf i ∧ dg (ng i) = dg i := by decide
    have h3 : Function.Bijective ng := Function.Involutive.bijective h1
    rw [a, a, map_sum, ← h3.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    rw [w_ng, av, (h2 i).1, (h2 i).2, ← av]
    simp only [neg_inj]
    split_ifs <;> simp

/-! ### The moments -/
lemma M2_T (ε : ℝ) (I : Finset (Fin 6)) : M2 (T I) (a ε) = ∑ i ∈ I, av ε i ^ 2 := by
  rw [M2, T, sum_image fun i _ j _ h => w_inj h]
  refine sum_congr rfl fun i _ => ?_
  rw [a_w, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- coefficients of the fourth moment -/
def cnt (I : Finset (Fin 6)) (d : ℕ) : ℤ := ∑ i ∈ I, ∑ j ∈ I, ∑ l ∈ I, ∑ m ∈ I, if pv i + pv j + pv l + pv m = 0 ∧ dg i + dg j + dg l + dg m = d then cf i * cf j * cf l * cf m else 0

lemma dg_le : ∀ i, dg i ≤ 1 := by decide

lemma M4_T (ε : ℝ) (I : Finset (Fin 6)) : (M4 (T I) (a ε)).re = ∑ d ∈ range 5, (cnt I d : ℝ) * ε ^ d := by
  have e : ∀ i j l m, (if w i + w j + w l + w m = 0 then a ε (w i) * a ε (w j) * a ε (w l) * a ε (w m) else 0 : ℂ)
      = ((∑ d ∈ range 5, ((if pv i + pv j + pv l + pv m = 0 ∧ dg i + dg j + dg l + dg m = d then cf i * cf j * cf l * cf m else 0 : ℤ) : ℝ) * ε ^ d : ℝ) : ℂ) := by
    intro i j l m
    by_cases h : pv i + pv j + pv l + pv m = 0
    · rw [if_pos ((w_sum i j l m).2 h), sum_eq_single (dg i + dg j + dg l + dg m) (fun d _ hd => by rw [if_neg fun h' => hd h'.2.symm]; simp)
        (fun h' => absurd (mem_range.2 (by have := dg_le i; have := dg_le j; have := dg_le l; have := dg_le m; omega)) h'), if_pos ⟨h, rfl⟩]
      simp only [a_w, av]; push_cast; ring
    · rw [if_neg fun h' => h ((w_sum i j l m).1 h')]
      simp [h]
  have im : ∀ F : ℂ → ℂ, ∑ k ∈ T I, F k = ∑ i ∈ I, F (w i) := fun F => sum_image fun i _ j _ h => w_inj h
  rw [M4, im]
  simp only [im, e]
  norm_cast
  simp only [cnt, Int.cast_sum, sum_mul]
  have sc : ∀ G : Fin 6 → ℕ → ℝ, ∑ d ∈ range 5, ∑ i ∈ I, G i d = ∑ i ∈ I, ∑ d ∈ range 5, G i d := fun G => sum_comm
  simp only [sc]

lemma cnt_all : (cnt univ 0, cnt univ 1, cnt univ 2, cnt univ 3, cnt univ 4) = (6, 0, 24, 0, 36) := by decide +kernel
def cla (j : Fin 3) : Finset (Fin 6) := univ.filter fun i => cl i = j
lemma cnt_0 : (cnt (cla 0) 0, cnt (cla 0) 1, cnt (cla 0) 2, cnt (cla 0) 3, cnt (cla 0) 4) = (6, 0, 0, 0, 0) := by decide +kernel
lemma cnt_1 : (cnt (cla 1) 0, cnt (cla 1) 1, cnt (cla 1) 2, cnt (cla 1) 3, cnt (cla 1) 4) = (0, 0, 0, 0, 6) := by decide +kernel
lemma cnt_2 : (cnt (cla 2) 0, cnt (cla 2) 1, cnt (cla 2) 2, cnt (cla 2) 3, cnt (cla 2) 4) = (0, 0, 0, 0, 6) := by decide +kernel

/-! ### The three stars -/
lemma ns_e : ‖w 0‖ ^ 2 = 1 := by simp [w, pv]
lemma ns_k : ‖w 2‖ ^ 2 = 1 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [w, pv, k0]
  simp
  have := y0_sq
  have := sqrt3_sq
  nlinarith
lemma ns_k' : ‖w 4‖ ^ 2 = q ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, q_sq, Q]
  simp only [w, pv, k0]
  simp
  have := y0_sq
  have := sqrt3_sq
  nlinarith

lemma n_e : ‖w 0‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ns_e
lemma n_k : ‖w 2‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ns_k
lemma n_k' : ‖w 4‖ = q := (sq_eq_sq₀ (norm_nonneg _) q_pos.le).1 ns_k'
lemma w0 : w 0 = 1 := by simp [w, pv]
lemma w2 : w 2 = k0 := by simp [w, pv]
lemma w4 : w 4 = 2 + k0 := by simp [w, pv]
lemma wK : ∀ i, w i ∈ Kset := by
  have h : ∀ i : Fin 6, i = 0 ∨ i = 2 ∨ i = 4 ∨ i = ng 0 ∨ i = ng 2 ∨ i = ng 4 := by decide
  intro i
  rcases h i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl n_e
  · exact Or.inl n_k
  · exact Or.inr n_k'
  · rw [w_ng]; exact neg_mem_K (Or.inl n_e)
  · rw [w_ng]; exact neg_mem_K (Or.inl n_k)
  · rw [w_ng]; exact neg_mem_K (Or.inr n_k')

lemma no_re (n : ℤ) (h : ∃ i, (Dc i).re = (√3 + n) / 4) : False := by
  obtain ⟨i, hi⟩ := h
  rw [Dc, toC_re] at hi
  have := (int_sqrt3 (m := 4 * (Dvec i).1 + 2 * (Dvec i).2.2.1 - n) (n := 2 * (Dvec i).2.1 - 1) (by push_cast; linarith)).2
  omega

lemma ne_ek : starIdx (w 2) ≠ starIdx (w 0) := by
  intro h
  rw [starIdx_short n_e, w0] at h
  obtain ⟨i, hi⟩ := mem_star (wK 2) norm_one h
  rw [one_mul, w2] at hi
  exact no_re (-3) ⟨i, by rw [← hi, k0]; push_cast; ring⟩
lemma ne_ek' : starIdx (w 4) ≠ starIdx (w 0) := by
  intro h
  rw [starIdx_short n_e, w0] at h
  obtain ⟨i, hi⟩ := mem_star (wK 4) norm_one h
  rw [one_mul, w4] at hi
  exact no_re 5 ⟨i, by rw [← hi, k0]; simp; ring⟩
lemma ne_kk' : starIdx (w 4) ≠ starIdx (w 2) := by
  intro h
  rw [starIdx_short n_k] at h
  obtain ⟨i, hi⟩ := mem_star (wK 4) n_k h
  have h1 : (starRingEnd ℂ) (w 2) * w 4 = Dc i := by
    rw [hi, ← mul_assoc, conj_mul_self_of_norm, n_k]; simp
  have h2 : (starRingEnd ℂ) (w 2) * w 4 = 2 * (starRingEnd ℂ) k0 + 1 := by
    have h3 := conj_mul_self_of_norm (k := w 2)
    rw [n_k] at h3
    rw [w4, mul_add, ← w2, h3]; push_cast; ring
  rw [h2] at h1
  have h4 := congrArg Complex.re h1
  rw [Dc, toC_re] at h4
  simp only [add_re, mul_re, conj_re, k0, one_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at h4
  obtain ⟨h5, h6⟩ := int_sqrt3 (m := 2 * (Dvec i).1 + (Dvec i).2.2.1 + 1) (n := (Dvec i).2.1 - 1) (by push_cast; linarith)
  have key : ∀ i, 2 * (Dvec i).1 + (Dvec i).2.2.1 + 1 = 0 → (Dvec i).2.1 - 1 = 0 → False := by decide
  exact key i h5 h6

lemma idx (i : Fin 6) : starIdx (w i) = starIdx (w (![0, 2, 4] (cl i))) := by
  have h : ∀ i : Fin 6, i = ![0, 2, 4] (cl i) ∨ i = ng (![0, 2, 4] (cl i)) := by decide
  rcases h i with h | h
  · rw [← h]
  · conv_lhs => rw [h, w_ng, starIdx_neg]

lemma idx_inj : Function.Injective fun j : Fin 3 => starIdx (w (![0, 2, 4] j)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; first | exact ne_ek h | exact ne_ek h.symm | exact ne_ek' h | exact ne_ek' h.symm | exact ne_kk' h | exact ne_kk' h.symm)

lemma stars_eq : stars (T univ) = univ.image fun j : Fin 3 => starIdx (w (![0, 2, 4] j)) := by
  have hs : ∀ j : Fin 3, cl (![0, 2, 4] j) = j := by decide
  ext u
  simp only [stars, T, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨cl i, (idx i).symm⟩
  · rintro ⟨j, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩
lemma onStar_eq (j : Fin 3) : onStar (T univ) (starIdx (w (![0, 2, 4] j))) = T (cla j) := by
  ext k
  simp only [mem_onStar, T, cla, mem_image, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩; rw [idx] at h; exact ⟨i, idx_inj h, rfl⟩
  · rintro ⟨i, rfl, rfl⟩; exact ⟨⟨i, rfl⟩, idx i⟩

lemma sum_stars (F : Finset ℂ → ℝ) : ∑ u ∈ stars (T univ), F (onStar (T univ) u) = F (T (cla 0)) + F (T (cla 1)) + F (T (cla 2)) := by
  rw [stars_eq, sum_image fun i _ j _ h => idx_inj h]
  simp only [onStar_eq, Fin.sum_univ_three]

/-- the computation for the family of the paper -/
theorem upper_of_family {κ : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∑ u ∈ stars (T univ), (M4 (onStar (T univ) u) (a ε)).re
    + κ * (M2 (T univ) (a ε) ^ 2 - ∑ u ∈ stars (T univ), M2 (onStar (T univ) u) (a ε) ^ 2) ≤ (M4 (T univ) (a ε)).re) : κ ≤ 3 / 2 := by
  have key : ∀ ε : ℝ, 0 < ε → κ * (16 + 8 * ε ^ 2) ≤ 24 + 24 * ε ^ 2 := by
    intro ε hε
    have h1 := h ε hε
    rw [sum_stars fun S => (M4 S (a ε)).re, sum_stars fun S => M2 S (a ε) ^ 2] at h1
    simp only [M4_T, M2_T, sum_range_succ, range_zero, sum_empty] at h1
    have c0 := cnt_all
    have c1 := cnt_0
    have c2 := cnt_1
    have c3 := cnt_2
    simp only [Prod.mk.injEq] at c0 c1 c2 c3
    rw [c0.1, c0.2.1, c0.2.2.1, c0.2.2.2.1, c0.2.2.2.2, c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2, c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2,
      c3.1, c3.2.1, c3.2.2.1, c3.2.2.2.1, c3.2.2.2.2] at h1
    have e0 : cla 0 = {0, 1} := by decide
    have e1 : cla 1 = {2, 3} := by decide
    have e2 : cla 2 = {4, 5} := by decide
    rw [e0, e1, e2, sum_pair (by decide), sum_pair (by decide), sum_pair (by decide)] at h1
    simp only [Fin.sum_univ_six, av] at h1
    have v : cf 0 = 1 ∧ cf 1 = 1 ∧ cf 2 = 1 ∧ cf 3 = 1 ∧ cf 4 = -1 ∧ cf 5 = -1 ∧ dg 0 = 0 ∧ dg 1 = 0 ∧ dg 2 = 1 ∧ dg 3 = 1 ∧ dg 4 = 1 ∧ dg 5 = 1 := by decide
    obtain ⟨v0, v1, v2, v3, v4, v5, d0, d1, d2, d3, d4, d5⟩ := v
    rw [v0, v1, v2, v3, v4, v5, d0, d1, d2, d3, d4, d5] at h1
    push_cast at h1
    have h2 : ε ^ 2 * (κ * (16 + 8 * ε ^ 2)) ≤ ε ^ 2 * (24 + 24 * ε ^ 2) := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  by_contra hk
  push Not at hk
  have hd : 0 < κ - 3 / 2 := by linarith
  set ε := √(min 1 ((κ - 3 / 2) / 2)) with hε
  have h0 : 0 < min 1 ((κ - 3 / 2) / 2) := lt_min one_pos (by linarith)
  have h1 := key ε (Real.sqrt_pos.2 h0)
  rw [hε, Real.sq_sqrt h0.le] at h1
  have h2 : min 1 ((κ - 3 / 2) / 2) ≤ (κ - 3 / 2) / 2 := min_le_right _ _
  nlinarith

lemma T_K : ∀ k ∈ T univ, k ∈ Kset := fun k hk => by obtain ⟨i, _, rfl⟩ := mem_image.1 hk; exact wK i

/-- **Proposition 4.3**, upper bound: a constant `κ` for which the inequality of Theorem 4.1 holds for all real trigonometric
polynomials with wave vectors on the two circles is at most `3/2`. -/
theorem proposition_4_3_upper {κ : ℝ} (h : ∀ (S : Finset ℂ) (a : ℂ → ℂ), (∀ k ∈ S, k ∈ Kset) → IsTrig S a →
    ∑ u ∈ stars S, (M4 (onStar S u) a).re + κ * (M2 S a ^ 2 - ∑ u ∈ stars S, M2 (onStar S u) a ^ 2) ≤ (M4 S a).re) : κ ≤ 3 / 2 :=
  upper_of_family fun ε _ => h (T univ) (a ε) T_K (trig ε)

/-- **Proposition 4.3** for trigonometric polynomials: the best constant in Theorem 4.1 lies in `[17/20, 3/2]`. -/
theorem proposition_4_3 : sSup {κ : ℝ | ∀ (S : Finset ℂ) (a : ℂ → ℂ), (∀ k ∈ S, k ∈ Kset) → IsTrig S a →
    ∑ u ∈ stars S, (M4 (onStar S u) a).re + κ * (M2 S a ^ 2 - ∑ u ∈ stars S, M2 (onStar S u) a ^ 2) ≤ (M4 S a).re} ∈ Set.Icc (17 / 20 : ℝ) (3 / 2) := by
  have h : (17 / 20 : ℝ) ∈ {κ : ℝ | ∀ (S : Finset ℂ) (a : ℂ → ℂ), (∀ k ∈ S, k ∈ Kset) → IsTrig S a →
    ∑ u ∈ stars S, (M4 (onStar S u) a).re + κ * (M2 S a ^ 2 - ∑ u ∈ stars S, M2 (onStar S u) a ^ 2) ≤ (M4 S a).re} := fun S a hK ht => between_stars hK ht
  exact ⟨le_csSup ⟨3 / 2, fun κ hκ => proposition_4_3_upper hκ⟩ h, csSup_le ⟨_, h⟩ fun κ hκ => proposition_4_3_upper hκ⟩
end Dodecagonal.Kappa
