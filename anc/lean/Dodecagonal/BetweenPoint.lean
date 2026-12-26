import Dodecagonal.Rigid
import Dodecagonal.BetweenC3
import Dodecagonal.BetweenPSD

/-! # The weights of a zero-sum quadruple (pointwise part of Proposition 4.2) -/

namespace Dodecagonal.Between
open Complex Real

lemma Q_eq : Q = 2 + √3 := rfl

lemma s3_ne_one : (2 + √3 : ℝ) ≠ 1 := by have := s3_lo; intro h; linarith

/-! ### Geometry of pairs -/

instance decZZ : DecidableEq (ℤ × ℤ) := inferInstance
instance decMemZZ (x : ℤ × ℤ) (l : List (ℤ × ℤ)) : Decidable (x ∈ l) :=
  List.instDecidableMemOfLawfulBEq x l

lemma tied_form : ∀ i j : Fin 24, Dvec i + Dvec j ≠ 0 →
    (i.1 < 12 ∧ j.1 < 12 → (formA (Dvec i + Dvec j), formB (Dvec i + Dvec j)) ∈
      [(2, -1), (1, 0), (2, 0), (3, 0), (2, 1), ((4, 0) : ℤ × ℤ)]) ∧
    (¬ i.1 < 12 ∧ ¬ j.1 < 12 → (formA (Dvec i + Dvec j), formB (Dvec i + Dvec j)) ∈
      [(1, 0), (2, 1), (4, 2), (6, 3), (7, 4), ((8, 4) : ℤ × ℤ)]) ∧
    ((i.1 < 12 ∧ ¬ j.1 < 12) ∨ (¬ i.1 < 12 ∧ j.1 < 12) →
      (formA (Dvec i + Dvec j), formB (Dvec i + Dvec j)) ∈
      [(1, 0), (2, 0), (2, 1), (4, 1), (4, 2), ((5, 2) : ℤ × ℤ)]) := by
  decide +kernel

lemma tied_rep {k l : ℂ} (hk : k ∈ Kset) (hl : l ∈ Kset) (h : starIdx k = starIdx l)
    (h0 : k + l ≠ 0) : ∃ i j : Fin 24, ‖Dc i‖ = ‖k‖ ∧ ‖Dc j‖ = ‖l‖ ∧ Dvec i + Dvec j ≠ 0 ∧
      ‖k + l‖ ^ 2 = formA (Dvec i + Dvec j) + formB (Dvec i + Dvec j) * √3 := by
  obtain ⟨u, hu, e⟩ := exists_star hk
  obtain ⟨i, e1⟩ := mem_star hk hu e
  obtain ⟨j, e2⟩ := mem_star hl hu (h.symm.trans e)
  have hs : k + l = u * toC (Dvec i + Dvec j) := by rw [e1, e2, toC_add]; simp only [Dc]; ring
  refine ⟨i, j, by rw [e1, norm_mul, hu, one_mul], by rw [e2, norm_mul, hu, one_mul], ?_, ?_⟩
  · intro h1; apply h0; rw [hs, h1, toC_zero, mul_zero]
  · rw [hs, norm_mul, hu, one_mul, norm_sq_toC]

lemma idx_short {i : Fin 24} (h : ‖Dc i‖ = 1) : i.1 < 12 := by
  by_contra hc; rw [norm_Dc_long i hc] at h; exact q_ne_one h
lemma idx_long {i : Fin 24} (h : ‖Dc i‖ = q) : ¬ i.1 < 12 := by
  intro hc; rw [norm_Dc_short i hc] at h; exact q_ne_one h.symm

lemma tied_SS {k l : ℂ} (hk : ‖k‖ = 1) (hl : ‖l‖ = 1) (h : starIdx k = starIdx l)
    (h0 : k + l ≠ 0) : TSS (‖k + l‖ ^ 2) := by
  obtain ⟨i, j, e1, e2, h1, h2⟩ := tied_rep (Or.inl hk) (Or.inl hl) h h0
  have := (tied_form i j h1).1 ⟨idx_short (e1.trans hk), idx_short (e2.trans hl)⟩
  rw [h2]
  generalize formA (Dvec i + Dvec j) = A at *
  generalize formB (Dvec i + Dvec j) = B at *
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  unfold TSS
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; push_cast; ring
  · right; left; push_cast; ring
  · right; right; left; push_cast; ring
  · right; right; right; left; push_cast; ring
  · right; right; right; right; left; push_cast; ring
  · right; right; right; right; right; push_cast; ring

lemma tied_LL {k l : ℂ} (hk : ‖k‖ = q) (hl : ‖l‖ = q) (h : starIdx k = starIdx l)
    (h0 : k + l ≠ 0) : TLL (‖k + l‖ ^ 2) := by
  obtain ⟨i, j, e1, e2, h1, h2⟩ := tied_rep (Or.inr hk) (Or.inr hl) h h0
  have := (tied_form i j h1).2.1 ⟨idx_long (e1.trans hk), idx_long (e2.trans hl)⟩
  rw [h2]
  generalize formA (Dvec i + Dvec j) = A at *
  generalize formB (Dvec i + Dvec j) = B at *
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  unfold TLL
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; push_cast; ring
  · right; left; push_cast; ring
  · right; right; left; push_cast; ring
  · right; right; right; left; push_cast; ring
  · right; right; right; right; left; push_cast; ring
  · right; right; right; right; right; push_cast; ring

lemma tied_SL {k l : ℂ} (hkl : (‖k‖ = 1 ∧ ‖l‖ = q) ∨ (‖k‖ = q ∧ ‖l‖ = 1))
    (h : starIdx k = starIdx l) (h0 : k + l ≠ 0) : TSL (‖k + l‖ ^ 2) := by
  have hk : k ∈ Kset := by rcases hkl with h | h; exacts [Or.inl h.1, Or.inr h.1]
  have hl : l ∈ Kset := by rcases hkl with h | h; exacts [Or.inr h.2, Or.inl h.2]
  obtain ⟨i, j, e1, e2, h1, h2⟩ := tied_rep hk hl h h0
  have := (tied_form i j h1).2.2 (by
    rcases hkl with h | h
    · left; exact ⟨idx_short (e1.trans h.1), idx_long (e2.trans h.2)⟩
    · right; exact ⟨idx_long (e1.trans h.1), idx_short (e2.trans h.2)⟩)
  rw [h2]
  generalize formA (Dvec i + Dvec j) = A at *
  generalize formB (Dvec i + Dvec j) = B at *
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  unfold TSL
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; push_cast; ring
  · right; left; push_cast; ring
  · right; right; left; push_cast; ring
  · right; right; right; left; push_cast; ring
  · right; right; right; right; left; push_cast; ring
  · right; right; right; right; right; push_cast; ring

/-! ### The weights -/

open Classical in
/-- Indicator of an active short-short pair. -/
noncomputable def sS (k l : ℂ) : ℝ := if ‖k‖ = 1 ∧ ‖l‖ = 1 ∧ ¬ TSS (‖k + l‖ ^ 2) then 1 else 0
open Classical in
noncomputable def sL (k l : ℂ) : ℝ := if ‖k‖ = q ∧ ‖l‖ = q ∧ ¬ TLL (‖k + l‖ ^ 2) then 1 else 0
open Classical in
noncomputable def sM (k l : ℂ) : ℝ :=
  if ((‖k‖ = 1 ∧ ‖l‖ = q) ∨ (‖k‖ = q ∧ ‖l‖ = 1)) ∧ ¬ TSL (‖k + l‖ ^ 2) then 1 else 0

/-- The quadruple consists of the pairs `{k₁, k₂}` and `{-k₁, -k₂}`. -/
def Opp (k₁ k₂ k₃ k₄ : ℂ) : Prop := (k₃ = -k₁ ∧ k₄ = -k₂) ∨ (k₃ = -k₂ ∧ k₄ = -k₁)

open Classical in
/-- The matrix entry `G_{σσ'}(s)` read by the splitting `{k₁,k₂}, {k₃,k₄}`. -/
noncomputable def ww (t : ℝ) (a b c a' b' c' : ℝ) (o : Prop) : ℝ :=
  gS t * (a * a') + gL t * (b * b') + fC t * (a * b' + b * a') + fA t * (a * c' + c * a')
    + fB t * (b * c' + c * b') + (fD t + if o then gM t - fD t else 0) * (c * c')

open Classical in
noncomputable def vv (k₁ k₂ k₃ k₄ : ℂ) : ℝ :=
  if k₁ + k₂ = 0 then 0 else
    ww (‖k₁ + k₂‖ ^ 2) (sS k₁ k₂) (sL k₁ k₂) (sM k₁ k₂) (sS k₃ k₄) (sL k₃ k₄) (sM k₃ k₄)
      (Opp k₁ k₂ k₃ k₄)

lemma ww_comm (t a b c a' b' c' : ℝ) (o : Prop) : ww t a b c a' b' c' o = ww t a' b' c' a b c o := by
  unfold ww; ring

lemma sS_comm (k l : ℂ) : sS k l = sS l k := by
  unfold sS; rw [add_comm k l]; congr 1; apply propext; tauto
lemma sL_comm (k l : ℂ) : sL k l = sL l k := by
  unfold sL; rw [add_comm k l]; congr 1; apply propext; tauto
lemma sM_comm (k l : ℂ) : sM k l = sM l k := by
  unfold sM; rw [add_comm k l]; congr 1; apply propext; tauto

lemma norm_neg_add (k l : ℂ) : ‖-k + -l‖ = ‖k + l‖ := by rw [← neg_add, norm_neg]

lemma sS_neg (k l : ℂ) : sS (-k) (-l) = sS k l := by
  unfold sS; rw [norm_neg_add, norm_neg, norm_neg]
lemma sL_neg (k l : ℂ) : sL (-k) (-l) = sL k l := by
  unfold sL; rw [norm_neg_add, norm_neg, norm_neg]
lemma sM_neg (k l : ℂ) : sM (-k) (-l) = sM k l := by
  unfold sM; rw [norm_neg_add, norm_neg, norm_neg]

lemma vv_swap12 (k₁ k₂ k₃ k₄ : ℂ) : vv k₂ k₁ k₃ k₄ = vv k₁ k₂ k₃ k₄ := by
  have : Opp k₂ k₁ k₃ k₄ = Opp k₁ k₂ k₃ k₄ := by apply propext; unfold Opp; tauto
  simp only [vv, add_comm k₂ k₁, sS_comm k₂ k₁, sL_comm k₂ k₁, sM_comm k₂ k₁, this]

lemma vv_swap34 (k₁ k₂ k₃ k₄ : ℂ) : vv k₁ k₂ k₄ k₃ = vv k₁ k₂ k₃ k₄ := by
  have : Opp k₁ k₂ k₄ k₃ = Opp k₁ k₂ k₃ k₄ := by apply propext; unfold Opp; tauto
  simp only [vv, sS_comm k₄ k₃, sL_comm k₄ k₃, sM_comm k₄ k₃, this]

lemma vv_pairs {k₁ k₂ k₃ k₄ : ℂ} (h : k₁ + k₂ + k₃ + k₄ = 0) : vv k₃ k₄ k₁ k₂ = vv k₁ k₂ k₃ k₄ := by
  have h1 : k₃ + k₄ = -(k₁ + k₂) := by linear_combination h
  have : Opp k₃ k₄ k₁ k₂ = Opp k₁ k₂ k₃ k₄ := by
    apply propext; unfold Opp
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · left; exact ⟨by rw [a, neg_neg], by rw [b, neg_neg]⟩
      · right; exact ⟨by rw [b, neg_neg], by rw [a, neg_neg]⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · left; exact ⟨by rw [a, neg_neg], by rw [b, neg_neg]⟩
      · right; exact ⟨by rw [b, neg_neg], by rw [a, neg_neg]⟩
  simp only [vv, h1, norm_neg, neg_eq_zero, this]
  rw [ww_comm]

/-- The sum over the three splittings. -/
noncomputable def VV (k₁ k₂ k₃ k₄ : ℂ) : ℝ := vv k₁ k₂ k₃ k₄ + vv k₁ k₃ k₂ k₄ + vv k₁ k₄ k₂ k₃

lemma VV_swap34 (k₁ k₂ k₃ k₄ : ℂ) : VV k₁ k₂ k₄ k₃ = VV k₁ k₂ k₃ k₄ := by
  unfold VV; rw [vv_swap34 k₁ k₂ k₃ k₄]; ring
lemma VV_swap23 (k₁ k₂ k₃ k₄ : ℂ) : VV k₁ k₃ k₂ k₄ = VV k₁ k₂ k₃ k₄ := by
  unfold VV; rw [vv_swap34 k₁ k₄ k₂ k₃]; ring
lemma VV_swap12 {k₁ k₂ k₃ k₄ : ℂ} (h : k₁ + k₂ + k₃ + k₄ = 0) : VV k₂ k₁ k₃ k₄ = VV k₁ k₂ k₃ k₄ := by
  unfold VV
  rw [vv_swap12 k₁ k₂ k₃ k₄, ← vv_pairs (k₁ := k₂) (k₂ := k₃) (k₃ := k₁) (k₄ := k₄) (by linear_combination h),
    ← vv_pairs (k₁ := k₂) (k₂ := k₄) (k₃ := k₁) (k₄ := k₃) (by linear_combination h)]
  ring

/-! ### Quadruples inside one star -/

lemma s_tied {k l : ℂ} (hk : k ∈ Kset) (hl : l ∈ Kset) (h : starIdx k = starIdx l)
    (h0 : k + l ≠ 0) : sS k l = 0 ∧ sL k l = 0 ∧ sM k l = 0 := by
  refine ⟨if_neg ?_, if_neg ?_, if_neg ?_⟩
  · rintro ⟨h1, h2, h3⟩; exact h3 (tied_SS h1 h2 h h0)
  · rintro ⟨h1, h2, h3⟩; exact h3 (tied_LL h1 h2 h h0)
  · rintro ⟨h1, h3⟩; exact h3 (tied_SL h1 h h0)

lemma vv_tied {k₁ k₂ k₃ k₄ : ℂ} (hk : k₁ ∈ Kset) (hl : k₂ ∈ Kset) (h : starIdx k₁ = starIdx k₂) :
    vv k₁ k₂ k₃ k₄ = 0 := by
  by_cases h0 : k₁ + k₂ = 0
  · simp [vv, h0]
  · obtain ⟨e1, e2, e3⟩ := s_tied hk hl h h0
    simp [vv, h0, e1, e2, e3, ww]

lemma VV_star {k₁ k₂ k₃ k₄ : ℂ} (h1 : k₁ ∈ Kset) (h2 : k₂ ∈ Kset) (h3 : k₃ ∈ Kset) (h4 : k₄ ∈ Kset)
    (e2 : starIdx k₂ = starIdx k₁) (e3 : starIdx k₃ = starIdx k₁) (e4 : starIdx k₄ = starIdx k₁) :
    VV k₁ k₂ k₃ k₄ = 0 := by
  rw [VV, vv_tied h1 h2 e2.symm, vv_tied h1 h3 e3.symm, vv_tied h1 h4 e4.symm]; ring

/-- If one pair sum lies on the circles, the quadruple lies in one star. -/
lemma one_star {k₁ k₂ k₃ k₄ : ℂ} (h1 : k₁ ∈ Kset) (h2 : k₂ ∈ Kset) (h3 : k₃ ∈ Kset) (h4 : k₄ ∈ Kset)
    (h : k₁ + k₂ + k₃ + k₄ = 0) (ht : ‖k₁ + k₂‖ ^ 2 = 1 ∨ ‖k₁ + k₂‖ ^ 2 = 2 + √3) :
    starIdx k₂ = starIdx k₁ ∧ starIdx k₃ = starIdx k₁ ∧ starIdx k₄ = starIdx k₁ := by
  have hs : k₁ + k₂ ∈ Kset := by
    rcases ht with ht | ht
    · left; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ht
    · right
      have : ‖k₁ + k₂‖ ^ 2 = q ^ 2 := by rw [ht, q_sq]; rfl
      exact (pow_left_inj₀ (norm_nonneg _) q_pos.le two_ne_zero).1 this
  obtain ⟨a1, a2⟩ := rigid_ii h1 h2 (neg_mem_K hs) (by ring)
  obtain ⟨b1, b2⟩ := rigid_ii hs h3 h4 (by linear_combination h)
  rw [starIdx_neg] at a2
  exact ⟨a1, b1.trans a2, b2.trans a2⟩

/-! ### Opposite pairs -/

lemma mask_add {T : ℝ → Prop} {g : ℝ → ℝ} {R t : ℝ} (ht : T t ↔ T (R - t))
    (hg : g t + g (R - t) = 43 / 20) : mask T g t + mask T g (R - t) ≤ 43 / 20 := by
  by_cases h : T t
  · rw [mask_pos h, mask_pos (ht.1 h)]; norm_num
  · rw [mask_neg h, mask_neg (fun h' => h (ht.2 h')), hg]

lemma TSS_symm {t : ℝ} (h0 : t ≠ 0) (h4 : 4 - t ≠ 0) : TSS t ↔ TSS (4 - t) := by
  have key : ∀ {t : ℝ}, 4 - t ≠ 0 → TSS t → TSS (4 - t) := by
    intro t h4 h
    unfold TSS at *
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · right; right; right; right; left; ring
    · right; right; right; left; norm_num
    · right; right; left; norm_num
    · right; left; norm_num
    · left; ring
    · exact absurd (by norm_num) h4
  exact ⟨key h4, fun h => by have := key (t := 4 - t) (by simpa using h0) h; simpa using this⟩

lemma TLL_symm {t : ℝ} (h0 : t ≠ 0) (h4 : 4 * (2 + √3) - t ≠ 0) : TLL t ↔ TLL (4 * (2 + √3) - t) := by
  have key : ∀ {t : ℝ}, 4 * (2 + √3) - t ≠ 0 → TLL t → TLL (4 * (2 + √3) - t) := by
    intro t h4 h
    unfold TLL at *
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · right; right; right; right; left; ring
    · right; right; right; left; ring
    · right; right; left; ring
    · right; left; ring
    · left; ring
    · exact absurd (by ring) h4
  exact ⟨key h4, fun h => by have := key (t := 4 * (2 + √3) - t) (by simpa using h0) h; simpa using this⟩

lemma TSL_symm {t : ℝ} : TSL t ↔ TSL (2 * (3 + √3) - t) := by
  have key : ∀ {t : ℝ}, TSL t → TSL (2 * (3 + √3) - t) := by
    intro t h
    unfold TSL at *
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · right; right; right; right; right; ring
    · right; right; right; right; left; ring
    · right; right; right; left; ring
    · right; right; left; ring
    · right; left; ring
    · left; ring
  exact ⟨key, fun h => by have := key h; simpa using this⟩

lemma par_law (k l : ℂ) : ‖k + -l‖ ^ 2 = 2 * (‖k‖ ^ 2 + ‖l‖ ^ 2) - ‖k + l‖ ^ 2 := by
  have := parallelogram_law_with_norm ℝ k l
  rw [← sub_eq_add_neg]; simp only [pow_two]; linarith

lemma mem_K_iff {k : ℂ} : k ∈ Kset ↔ ‖k‖ = 1 ∨ ‖k‖ = q := Iff.rfl

lemma vv_opp {k l : ℂ} (h0 : k + l ≠ 0) :
    vv k l (-k) (-l) = gS (‖k + l‖ ^ 2) * sS k l + gL (‖k + l‖ ^ 2) * sL k l
      + gM (‖k + l‖ ^ 2) * sM k l := by
  have hq := q_ne_one
  have hO : Opp k l (-k) (-l) := Or.inl ⟨rfl, rfl⟩
  have a1 : sS k l * sS k l = sS k l := by unfold sS; split_ifs <;> simp
  have a2 : sL k l * sL k l = sL k l := by unfold sL; split_ifs <;> simp
  have a3 : sM k l * sM k l = sM k l := by unfold sM; split_ifs <;> simp
  have a4 : sS k l * sL k l = 0 := by
    unfold sS sL; split_ifs with h1 h2 <;> simp
    exact hq (h2.1.symm.trans h1.1)
  have a5 : sS k l * sM k l = 0 := by
    unfold sS sM; split_ifs with h1 h2 <;> simp
    rcases h2.1 with h2 | h2
    · exact hq (h2.2.symm.trans h1.2.1)
    · exact hq (h2.1.symm.trans h1.1)
  have a6 : sL k l * sM k l = 0 := by
    unfold sL sM; split_ifs with h1 h2 <;> simp
    rcases h2.1 with h2 | h2
    · exact hq (h1.1.symm.trans h2.1)
    · exact hq (h1.2.1.symm.trans h2.2)
  rw [vv, if_neg h0, ww, if_pos hO, sS_neg, sL_neg, sM_neg]
  linear_combination gS (‖k + l‖ ^ 2) * a1 + gL (‖k + l‖ ^ 2) * a2 + gM (‖k + l‖ ^ 2) * a3
    + 2 * fC (‖k + l‖ ^ 2) * a4 + 2 * fA (‖k + l‖ ^ 2) * a5 + 2 * fB (‖k + l‖ ^ 2) * a6

/-- **(C2)** for a quadruple `k, -k, l, -l`. -/
lemma vv_opp_add {k l : ℂ} (hk : k ∈ Kset) (hl : l ∈ Kset) (h0 : k + l ≠ 0) (h1 : k + -l ≠ 0) :
    vv k l (-k) (-l) + vv k (-l) (-k) l ≤ 43 / 20 := by
  have hq := q_ne_one
  have e := vv_opp h1
  rw [neg_neg] at e
  rw [vv_opp h0, e]
  have hp := par_law k l
  have t0 : ‖k + l‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h0)
  have t1 : ‖k + -l‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h1)
  generalize ht : ‖k + l‖ ^ 2 = t at *
  generalize ht' : ‖k + -l‖ ^ 2 = t' at *
  rcases mem_K_iff.1 hk with hk | hk <;> rcases mem_K_iff.1 hl with hl | hl
  · obtain rfl : t' = 4 - t := by rw [hp, hk, hl]; ring
    have s1 : ∀ g : ℝ → ℝ, g t * sS k l = mask TSS g t := by
      intro g; simp only [sS, hk, hl, ht, true_and, mask]; split_ifs <;> simp_all
    have s2 : ∀ g : ℝ → ℝ, g (4 - t) * sS k (-l) = mask TSS g (4 - t) := by
      intro g; simp only [sS, hk, hl, ht', norm_neg, true_and, mask]; split_ifs <;> simp_all
    have s3 : ∀ l, sL k l = 0 := fun l => if_neg (by rw [hk]; exact fun h => hq h.1.symm)
    have s4 : sM k l = 0 := if_neg (by rw [hk, hl]; rintro ⟨h | h, -⟩; exacts [hq h.2.symm, hq h.1.symm])
    have s5 : sM k (-l) = 0 :=
      if_neg (by rw [norm_neg, hk, hl]; rintro ⟨h | h, -⟩; exacts [hq h.2.symm, hq h.1.symm])
    rw [s1, s2, s3, s3, s4, s5]
    simpa using mask_add (TSS_symm t0 t1) (gS_add t)
  · obtain rfl : t' = 2 * (3 + √3) - t := by rw [hp, hk, hl, q_sq, Q_eq]; ring
    have s1 : ∀ g : ℝ → ℝ, g t * sM k l = mask TSL g t := by
      intro g; simp only [sM, hk, hl, ht, true_and, mask, true_or]; split_ifs <;> simp_all
    have s2 : ∀ g : ℝ → ℝ, g (2 * (3 + √3) - t) * sM k (-l) = mask TSL g (2 * (3 + √3) - t) := by
      intro g; simp only [sM, hk, hl, ht', norm_neg, true_and, mask, true_or]; split_ifs <;> simp_all
    have s3 : ∀ l, sL k l = 0 := fun l => if_neg (by rw [hk]; exact fun h => hq h.1.symm)
    have s4 : sS k l = 0 := if_neg (by rw [hl]; exact fun h => hq h.2.1)
    have s5 : sS k (-l) = 0 := if_neg (by rw [norm_neg, hl]; exact fun h => hq h.2.1)
    rw [s1, s2, s3, s3, s4, s5]
    simpa using mask_add TSL_symm (gM_add t)
  · obtain rfl : t' = 2 * (3 + √3) - t := by rw [hp, hk, hl, q_sq, Q_eq]; ring
    have s1 : ∀ g : ℝ → ℝ, g t * sM k l = mask TSL g t := by
      intro g; simp only [sM, hk, hl, ht, true_and, mask, or_true]; split_ifs <;> simp_all
    have s2 : ∀ g : ℝ → ℝ, g (2 * (3 + √3) - t) * sM k (-l) = mask TSL g (2 * (3 + √3) - t) := by
      intro g; simp only [sM, hk, hl, ht', norm_neg, true_and, mask, or_true]; split_ifs <;> simp_all
    have s3 : ∀ l, sS k l = 0 := fun l => if_neg (by rw [hk]; exact fun h => hq h.1)
    have s4 : sL k l = 0 := if_neg (by rw [hl]; exact fun h => hq h.2.1.symm)
    have s5 : sL k (-l) = 0 := if_neg (by rw [norm_neg, hl]; exact fun h => hq h.2.1.symm)
    rw [s1, s2, s3, s3, s4, s5]
    simpa using mask_add TSL_symm (gM_add t)
  · obtain rfl : t' = 4 * (2 + √3) - t := by rw [hp, hk, hl, q_sq, Q_eq]; ring
    have s1 : ∀ g : ℝ → ℝ, g t * sL k l = mask TLL g t := by
      intro g; simp only [sL, hk, hl, ht, true_and, mask]; split_ifs <;> simp_all
    have s2 : ∀ g : ℝ → ℝ, g (4 * (2 + √3) - t) * sL k (-l) = mask TLL g (4 * (2 + √3) - t) := by
      intro g; simp only [sL, hk, hl, ht', norm_neg, true_and, mask]; split_ifs <;> simp_all
    have s3 : ∀ l, sS k l = 0 := fun l => if_neg (by rw [hk]; exact fun h => hq h.1)
    have s4 : sM k l = 0 := if_neg (by rw [hk, hl]; rintro ⟨h | h, -⟩; exacts [hq h.1, hq h.2])
    have s5 : sM k (-l) = 0 :=
      if_neg (by rw [norm_neg, hk, hl]; rintro ⟨h | h, -⟩; exacts [hq h.1, hq h.2])
    rw [s1, s2, s3, s3, s4, s5]
    simpa using mask_add (TLL_symm t0 t1) (gL_add t)

end Dodecagonal.Between
