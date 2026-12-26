import Dodecagonal.OneStar
import Dodecagonal.OneStarCount

/-!
# Theorem 5.1: statement and equality cases
-/

open Complex Finset

namespace Dodecagonal.OneStar

open Checker

/-- `a_d = e^{iλ(d)}` for a homomorphism `λ : ℤ[ζ] → ℝ/2πℤ`. -/
def IsChar (a : Fin 24 → ℂ) : Prop :=
  ∃ l : IV →+ Real.Angle, ∀ i, a i = ((l (Dvec i)).toCircle : ℂ)

lemma val_one (l : List (ℕ × ℤ)) (h : ∀ p ∈ l, p.2 = 1) :
    val (dec (ext (fun _ => 1))) l = l.length := by
  induction l with
  | nil => simp [Checker.val]
  | cons p l ih =>
    have hd : ∀ n, dec (ext (fun _ => 1)) n = 1 := by
      intro n; simp [dec, ext]
    rw [val_cons, ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), h p List.mem_cons_self, hd]
    push_cast; simp; ring

lemma m3_one : m3 (fun _ => 1) = 192 := by
  have h := val_m3Terms (fun _ => 1) 1
  rw [val_one, length_m3Terms] at h
  · simpa using h.symm
  · intro p hp
    simp only [m3Terms, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hp; rfl

lemma m4_one : m4 (fun _ => 1) = 3384 := by
  have h := val_m4Terms (fun _ => 1) 1
  rw [val_one, length_m4Terms] at h
  · simpa using h.symm
  · intro p hp
    simp only [m4Terms, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hp; rfl

section char
variable {a : Fin 24 → ℂ} (h : IsChar a)
include h

lemma char_m2 : m2 a = 24 := by
  obtain ⟨l, hl⟩ := h
  have : ∀ i, a (negI i) * a i = 1 := by
    intro i
    rw [hl, hl, Dvec_negI, ← Circle.coe_mul, ← Real.Angle.toCircle_add, map_neg, neg_add_cancel,
      Real.Angle.toCircle_zero, Circle.coe_one]
  simp [m2, this]

lemma char_m3 : m3 a = 192 := by
  obtain ⟨l, hl⟩ := h
  rw [← m3_one, m3, m3]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hs
  · rw [hl, hl, hl, ← Circle.coe_mul, ← Circle.coe_mul, ← Real.Angle.toCircle_add,
      ← Real.Angle.toCircle_add, ← map_add, ← map_add, hs, map_zero, Real.Angle.toCircle_zero]
    simp
  · rfl

lemma char_m4 : m4 a = 3384 := by
  obtain ⟨l, hl⟩ := h
  rw [← m4_one, m4, m4]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  split_ifs with hs
  · rw [hl, hl, hl, hl, ← Circle.coe_mul, ← Circle.coe_mul, ← Circle.coe_mul,
      ← Real.Angle.toCircle_add, ← Real.Angle.toCircle_add, ← Real.Angle.toCircle_add,
      ← map_add, ← map_add, ← map_add, hs, map_zero, Real.Angle.toCircle_zero]
    simp
  · rfl

theorem char_Pt (t : ℝ) : Pt t a = 0 := by
  rw [Pt, char_m2 h, char_m3 h, char_m4 h]
  have : ((12 - 282 * t : ℝ) : ℂ) * 24 - 192 + (t : ℂ) * 3384 + ((3384 * t - 96 : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [this]; rfl

end char

lemma Pt_zero (a : Fin 24 → ℂ) (ha : ∀ i, a i = 0) (t : ℝ) : Pt t a = 3384 * t - 96 := by
  simp [Pt, m2, m3, m4, ha]

/-! ### From vanishing differences to characters -/

/-- The multiplicative relations among the amplitudes. -/
def Rel (a : Fin 24 → ℂ) : Prop :=
  a 4 = a 2 * a 6 ∧ a 5 = a 3 * a 7 ∧ a 12 = a 0 * a 1 ∧ a 13 = a 1 * a 2 ∧ a 14 = a 2 * a 3 ∧
  a 15 = a 3 * a 4 ∧ a 16 = a 4 * a 5 ∧ a 17 = a 5 * a 6

lemma diffSum_nonneg (a : Fin 24 → ℂ) (df : List ((ℕ × ℕ) × (ℕ × ℕ))) : 0 ≤ diffSum a df := by
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨d, _, rfl⟩ := hx
  positivity

lemma eq_of_diffSum {a : Fin 24 → ℂ} {df : List ((ℕ × ℕ) × (ℕ × ℕ))} (h : diffSum a df ≤ 0)
    {m m' : ℕ × ℕ} (hm : (m, m') ∈ df) : mon a m = mon a m' := by
  have h1 : ‖mon a m - mon a m'‖ ^ 2 ≤ diffSum a df := by
    apply List.single_le_sum
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨d, _, rfl⟩ := hx
      positivity
    · exact List.mem_map.2 ⟨_, hm, rfl⟩
  have h2 : ‖mon a m - mon a m'‖ = 0 := by
    have := h1.trans h
    have h3 := sq_nonneg ‖mon a m - mon a m'‖
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this h3)
  exact sub_eq_zero.1 (norm_eq_zero.1 h2)

instance decPP : DecidableEq ((ℕ × ℕ) × (ℕ × ℕ)) := inferInstance
instance decMem (x : (ℕ × ℕ) × (ℕ × ℕ)) (l : List ((ℕ × ℕ) × (ℕ × ℕ))) : Decidable (x ∈ l) :=
  List.instDecidableMemOfLawfulBEq x l

lemma rel_mem4 : ((4,24),(2,6)) ∈ diffs4 ∧ ((5,24),(3,7)) ∈ diffs4 ∧ ((12,24),(0,1)) ∈ diffs4 ∧
    ((13,24),(1,2)) ∈ diffs4 ∧ ((14,24),(2,3)) ∈ diffs4 ∧ ((15,24),(3,4)) ∈ diffs4 ∧
    ((16,24),(4,5)) ∈ diffs4 ∧ ((17,24),(5,6)) ∈ diffs4 := by decide +kernel
lemma rel_mem5 : ((4,24),(2,6)) ∈ diffs5 ∧ ((5,24),(3,7)) ∈ diffs5 ∧ ((12,24),(0,1)) ∈ diffs5 ∧
    ((13,24),(1,2)) ∈ diffs5 ∧ ((14,24),(2,3)) ∈ diffs5 ∧ ((15,24),(3,4)) ∈ diffs5 ∧
    ((16,24),(4,5)) ∈ diffs5 ∧ ((17,24),(5,6)) ∈ diffs5 := by decide +kernel

lemma mon_single (a : Fin 24 → ℂ) (i : ℕ) (hi : i < 24) : mon a (i, 24) = a ⟨i, hi⟩ := by
  simp [mon, ext, hi]
lemma mon_pair (a : Fin 24 → ℂ) (i j : ℕ) (hi : i < 24) (hj : j < 24) :
    mon a (i, j) = a ⟨i, hi⟩ * a ⟨j, hj⟩ := by
  simp [mon, ext, hi, hj]

lemma rel4 {a : Fin 24 → ℂ} (h : diffSum a diffs4 ≤ 0) : Rel a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := rel_mem4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [mon, ext] using eq_of_diffSum h h1
  · simpa [mon, ext] using eq_of_diffSum h h2
  · simpa [mon, ext] using eq_of_diffSum h h3
  · simpa [mon, ext] using eq_of_diffSum h h4
  · simpa [mon, ext] using eq_of_diffSum h h5
  · simpa [mon, ext] using eq_of_diffSum h h6
  · simpa [mon, ext] using eq_of_diffSum h h7
  · simpa [mon, ext] using eq_of_diffSum h h8

lemma rel5 {a : Fin 24 → ℂ} (h : diffSum a diffs5 ≤ 0) : Rel a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := rel_mem5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [mon, ext] using eq_of_diffSum h h1
  · simpa [mon, ext] using eq_of_diffSum h h2
  · simpa [mon, ext] using eq_of_diffSum h h3
  · simpa [mon, ext] using eq_of_diffSum h h4
  · simpa [mon, ext] using eq_of_diffSum h h5
  · simpa [mon, ext] using eq_of_diffSum h h6
  · simpa [mon, ext] using eq_of_diffSum h h7
  · simpa [mon, ext] using eq_of_diffSum h h8

section
variable {a : Fin 24 → ℂ} (ha : ∀ i, a (negI i) = (starRingEnd ℂ) (a i))
include ha

lemma mon_opp (i : Fin 24) : mon a (i.1, (negI i).1) = ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
  rw [mon]; simp only [ext_fin]
  rw [ha, mul_comm]; exact conj_mul_self_of_norm

lemma norm_neg_amp (i : Fin 24) : ‖a (negI i)‖ = ‖a i‖ := by rw [ha]; simp

lemma mods4 (h : diffSum a diffs4 ≤ 0) (i : Fin 24) : ‖a i‖ = ‖a 0‖ := by
  have key : ∀ i : Fin 24, i = 0 ∨ i = negI 0 ∨ ((0, 6), (i.1, (negI i).1)) ∈ diffs4 ∨
      ((0, 6), ((negI i).1, i.1)) ∈ diffs4 := by decide +kernel
  have main : ∀ i : Fin 24, ((0, 6), (i.1, (negI i).1)) ∈ diffs4 → ‖a i‖ = ‖a 0‖ := by
    intro i hi
    have e := eq_of_diffSum h hi
    have e0 : mon a (0, 6) = ((‖a 0‖ ^ 2 : ℝ) : ℂ) := mon_opp ha 0
    rw [mon_opp ha i, e0] at e
    have e' : ‖a 0‖ ^ 2 = ‖a i‖ ^ 2 := by exact_mod_cast e
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 e').symm
  rcases key i with rfl | rfl | hi | hi
  · rfl
  · exact norm_neg_amp ha 0
  · exact main i hi
  · rw [← norm_neg_amp ha i]
    apply main
    rw [negI_negI]; exact hi

lemma mods5 (h : diffSum a diffs5 ≤ 0) (i : Fin 24) : ‖a i‖ = 1 := by
  have key : ∀ i : Fin 24, ((24, 24), (i.1, (negI i).1)) ∈ diffs5 ∨
      ((24, 24), ((negI i).1, i.1)) ∈ diffs5 := by decide +kernel
  have main : ∀ i : Fin 24, ((24, 24), (i.1, (negI i).1)) ∈ diffs5 → ‖a i‖ = 1 := by
    intro i hi
    have e := eq_of_diffSum h hi
    have e0 : mon a (24, 24) = 1 := by simp [mon, ext]
    rw [mon_opp ha i, e0] at e
    have e' : (1 : ℝ) = ‖a i‖ ^ 2 := by exact_mod_cast e
    have := norm_nonneg (a i)
    nlinarith
  rcases key i with hi | hi
  · exact main i hi
  · rw [← norm_neg_amp ha i]
    apply main
    rw [negI_negI]; exact hi

omit ha in
lemma toCircle_arg {z : ℂ} (hz : ‖z‖ = 1) : (((z.arg : ℝ) : Real.Angle).toCircle : ℂ) = z := by
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at this
  rw [Real.Angle.toCircle_coe, Circle.coe_exp]
  simpa using this

/-- Unimodular amplitudes satisfying the relations form a character. -/
lemma isChar_of_rel (hr : Rel a) (h1 : ∀ i, ‖a i‖ = 1) : IsChar a := by
  let θ : Fin 24 → Real.Angle := fun i => ((a i).arg : ℝ)
  let l : IV →+ Real.Angle :=
    { toFun := fun v => v.1 • θ 0 + v.2.1 • θ 1 + v.2.2.1 • θ 2 + v.2.2.2 • θ 3
      map_zero' := by simp
      map_add' := by
        intro u v
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel }
  have hθ : ∀ i, ((θ i).toCircle : ℂ) = a i := fun i => toCircle_arg (h1 i)
  have hinv : ∀ i, a (negI i) = (a i)⁻¹ := by
    intro i
    rw [ha, Complex.inv_def, Complex.normSq_eq_norm_sq, h1]; simp
  have hneg : ∀ i, a i = ((l (Dvec i)).toCircle : ℂ) →
      a (negI i) = ((l (Dvec (negI i))).toCircle : ℂ) := by
    intro i hi
    rw [hinv, hi, Dvec_negI, map_neg, Real.Angle.toCircle_neg, Circle.coe_inv]
  have hadd : ∀ i j k, a k = a i * a j → Dvec k = Dvec i + Dvec j →
      a i = ((l (Dvec i)).toCircle : ℂ) → a j = ((l (Dvec j)).toCircle : ℂ) →
      a k = ((l (Dvec k)).toCircle : ℂ) := by
    intro i j k e1 e2 hi hj
    rw [e1, e2, map_add, Real.Angle.toCircle_add, Circle.coe_mul, ← hi, ← hj]
  have hl : ∀ v, l v = v.1 • θ 0 + v.2.1 • θ 1 + v.2.2.1 • θ 2 + v.2.2.2 • θ 3 := fun v => rfl
  have h0 : a 0 = ((l (Dvec 0)).toCircle : ℂ) := by
    rw [hl, show Dvec 0 = (1, 0, 0, 0) by decide +kernel]; simp [hθ]
  have h1' : a 1 = ((l (Dvec 1)).toCircle : ℂ) := by
    rw [hl, show Dvec 1 = (0, 1, 0, 0) by decide +kernel]; simp [hθ]
  have h2 : a 2 = ((l (Dvec 2)).toCircle : ℂ) := by
    rw [hl, show Dvec 2 = (0, 0, 1, 0) by decide +kernel]; simp [hθ]
  have h3 : a 3 = ((l (Dvec 3)).toCircle : ℂ) := by
    rw [hl, show Dvec 3 = (0, 0, 0, 1) by decide +kernel]; simp [hθ]
  have h6 : a 6 = ((l (Dvec 6)).toCircle : ℂ) := hneg 0 h0
  have h7 : a 7 = ((l (Dvec 7)).toCircle : ℂ) := hneg 1 h1'
  have h8 : a 8 = ((l (Dvec 8)).toCircle : ℂ) := hneg 2 h2
  have h9 : a 9 = ((l (Dvec 9)).toCircle : ℂ) := hneg 3 h3
  obtain ⟨r4, r5, r12, r13, r14, r15, r16, r17⟩ := hr
  have h4 := hadd 2 6 4 r4 (by decide +kernel) h2 h6
  have h5 := hadd 3 7 5 r5 (by decide +kernel) h3 h7
  have h10 : a 10 = ((l (Dvec 10)).toCircle : ℂ) := hneg 4 h4
  have h11 : a 11 = ((l (Dvec 11)).toCircle : ℂ) := hneg 5 h5
  have h12 := hadd 0 1 12 r12 (by decide +kernel) h0 h1'
  have h13 := hadd 1 2 13 r13 (by decide +kernel) h1' h2
  have h14 := hadd 2 3 14 r14 (by decide +kernel) h2 h3
  have h15 := hadd 3 4 15 r15 (by decide +kernel) h3 h4
  have h16 := hadd 4 5 16 r16 (by decide +kernel) h4 h5
  have h17 := hadd 5 6 17 r17 (by decide +kernel) h5 h6
  have h18 : a 18 = ((l (Dvec 18)).toCircle : ℂ) := hneg 12 h12
  have h19 : a 19 = ((l (Dvec 19)).toCircle : ℂ) := hneg 13 h13
  have h20 : a 20 = ((l (Dvec 20)).toCircle : ℂ) := hneg 14 h14
  have h21 : a 21 = ((l (Dvec 21)).toCircle : ℂ) := hneg 15 h15
  have h22 : a 22 = ((l (Dvec 22)).toCircle : ℂ) := hneg 16 h16
  have h23 : a 23 = ((l (Dvec 23)).toCircle : ℂ) := hneg 17 h17
  refine ⟨l, fun i => ?_⟩
  fin_cases i <;> assumption

lemma char_of_diff5 (h : diffSum a diffs5 ≤ 0) : IsChar a :=
  isChar_of_rel ha (rel5 h) (mods5 ha h)

lemma char_of_diff4 (h : diffSum a diffs4 ≤ 0) : (∀ i, a i = 0) ∨ IsChar a := by
  have hm := mods4 ha h
  have hr := rel4 h
  have h12 : ‖a 0‖ = ‖a 0‖ * ‖a 0‖ := by
    have := congrArg norm hr.2.2.1
    rw [norm_mul, hm 12, hm 1] at this; exact this
  by_cases h0 : ‖a 0‖ = 0
  · left; intro i; exact norm_eq_zero.1 ((hm i).trans h0)
  · right
    have h1 : ‖a 0‖ = 1 := by
      have := mul_left_cancel₀ h0 (a := ‖a 0‖) (b := 1) (c := ‖a 0‖) (by linarith)
      exact this.symm
    exact isChar_of_rel ha hr fun i => (hm i).trans h1

omit ha in
/-- `P_t` is affine in `t`. -/
lemma Pt_affine (t : ℝ) :
    Pt t a = (5 - 141 * t) * Pt (4 / 141) a + (141 * t - 4) * Pt (5 / 141) a := by
  have key : ∀ s : ℝ, Pt s a = (12 - 282 * s) * (m2 a).re - (m3 a).re + s * (m4 a).re
      + (3384 * s - 96) := by
    intro s
    simp only [Pt, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [key, key, key]; ring

/-- Theorem 5.1, quantitative form. -/
theorem Pt_bound {t : ℝ} (h4 : 4 / 141 ≤ t) (h5 : t ≤ 5 / 141) :
    1 / 100 * ((5 - 141 * t) * diffSum a diffs4 + (141 * t - 4) * diffSum a diffs5) ≤ Pt t a := by
  rw [Pt_affine t]
  have h1 := Pt4_bound ha
  have h2 := Pt5_bound ha
  have h3 : 0 ≤ 5 - 141 * t := by linarith
  have h6 : 0 ≤ 141 * t - 4 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h6]

/-- **Theorem 5.1 (a)**: `P_t ≥ 0`. -/
theorem Pt_nonneg {t : ℝ} (h4 : 4 / 141 ≤ t) (h5 : t ≤ 5 / 141) : 0 ≤ Pt t a := by
  refine le_trans ?_ (Pt_bound ha h4 h5)
  have h1 := diffSum_nonneg a diffs4
  have h2 := diffSum_nonneg a diffs5
  have h3 : 0 ≤ 5 - 141 * t := by linarith
  have h6 : 0 ≤ 141 * t - 4 := by linarith
  positivity

/-- **Theorem 5.1 (b)**: for `4/141 < t ≤ 5/141`, `P_t(a) = 0` exactly if `a` is a character. -/
theorem Pt_eq_zero_iff {t : ℝ} (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) : Pt t a = 0 ↔ IsChar a := by
  constructor
  · intro h
    have hb := Pt_bound ha h4.le h5
    rw [h] at hb
    apply char_of_diff5 ha
    have h1 := diffSum_nonneg a diffs4
    have h3 : 0 ≤ (5 - 141 * t) * diffSum a diffs4 := mul_nonneg (by linarith) h1
    have h6 : 0 < 141 * t - 4 := by linarith
    generalize diffSum a diffs4 = x at *
    generalize diffSum a diffs5 = y at *
    by_contra hc
    push Not at hc
    have := mul_pos h6 hc
    linarith
  · intro h; exact char_Pt h t

/-- **Theorem 5.1 (c)**: `P_{4/141}(a) = 0` exactly if `a = 0` or `a` is a character. -/
theorem Pt4_eq_zero_iff : Pt (4 / 141) a = 0 ↔ (∀ i, a i = 0) ∨ IsChar a := by
  constructor
  · intro h
    have hb := Pt4_bound ha
    rw [h] at hb
    exact char_of_diff4 ha (by linarith)
  · rintro (h | h)
    · rw [Pt_zero a h]; norm_num
    · exact char_Pt h _

end

end Dodecagonal.OneStar
