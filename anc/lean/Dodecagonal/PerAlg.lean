import Dodecagonal.Moments

/-! # Proposition 9.3: trigonometric polynomials whose wave vectors form isolated triads -/

namespace Dodecagonal
open Complex Finset

/-- trigonometric polynomials as a group algebra -/
abbrev Alg := AddMonoidAlgebra ℂ ℂ

/-- `∑_{k ∈ S} a_k e^{ik·x}` -/
noncomputable def pol (S : Finset ℂ) (a : ℂ → ℂ) : Alg := ∑ k ∈ S, AddMonoidAlgebra.single k (a k)

lemma pol_coeff (S : Finset ℂ) (a : ℂ → ℂ) (p : ℂ) : (pol S a).coeff p = if p ∈ S then a p else 0 := by
  classical
  rw [pol, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single_apply]
  rw [Finset.sum_ite_eq' S p]

lemma pol_mul_coeff (S S' : Finset ℂ) (a : ℂ → ℂ) (p : ℂ) :
    (pol S a * pol S' a).coeff p = ∑ k ∈ S, ∑ l ∈ S', if k + l = p then a k * a l else 0 := by
  classical
  rw [pol, pol, Finset.sum_mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single_apply]

/-- complex conjugation of functions -/
noncomputable def Jc : Alg →+* Alg :=
  (AddMonoidAlgebra.mapRingHom ℂ (starRingEnd ℂ)).comp (AddMonoidAlgebra.mapDomainRingHom ℂ (-AddMonoidHom.id ℂ))

lemma Jc_coeff (x : Alg) (p : ℂ) : (Jc x).coeff p = (starRingEnd ℂ) (x.coeff (-p)) := by
  rw [Jc, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom]
  congr 1
  change (Finsupp.mapDomain (fun z : ℂ => -z) x.coeff) p = _
  conv_lhs => rw [← neg_neg p]
  exact Finsupp.mapDomain_apply_of_injective (f := fun z : ℂ => -z) (fun a b h => neg_injective h) _ _

/-- real functions -/
def IsR (x : Alg) : Prop := Jc x = x

lemma isR_iff {x : Alg} : IsR x ↔ ∀ p, x.coeff (-p) = (starRingEnd ℂ) (x.coeff p) := by
  constructor
  · intro h p
    have := Jc_coeff x (-p)
    rw [h, neg_neg] at this; exact this
  · intro h
    refine AddMonoidAlgebra.ext (Finsupp.ext fun p => ?_)
    rw [Jc_coeff, h, Complex.conj_conj]

lemma IsR.mul {x y : Alg} (hx : IsR x) (hy : IsR y) : IsR (x * y) := by
  unfold IsR at *; rw [map_mul, hx, hy]

lemma isR_pol {S : Finset ℂ} {a : ℂ → ℂ} (h : IsTrig S a) : IsR (pol S a) := by
  refine isR_iff.2 fun p => ?_
  rw [pol_coeff, pol_coeff]
  by_cases hp : p ∈ S
  · rw [if_pos hp, if_pos (h.neg_mem p hp), h.conj]
  · rw [if_neg hp, if_neg (fun h' => hp (by simpa using h.neg_mem _ h')), map_zero]

/-- the mean of a product of real functions -/
lemma mean_mul (x : Alg) {y : Alg} (hy : IsR y) {P : Finset ℂ} (hP : x.coeff.support ⊆ P) :
    (x * y).coeff 0 = ∑ p ∈ P, x.coeff p * (starRingEnd ℂ) (y.coeff p) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, ← Finset.sum_subset hP]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← isR_iff.1 hy, Finsupp.sum, Finset.sum_eq_single (-k)]
    · rw [if_pos (add_neg_cancel k)]
    · intro l _ hl; rw [if_neg]; intro h; exact hl (eq_neg_of_add_eq_zero_right h)
    · intro h; rw [Finsupp.notMem_support_iff.1 h]; simp
  · intro p _ hp; rw [Finsupp.notMem_support_iff.1 hp, zero_mul]

lemma mean_sq {x : Alg} (hx : IsR x) {P : Finset ℂ} (hP : x.coeff.support ⊆ P) :
    (x * x).coeff 0 = ((∑ p ∈ P, ‖x.coeff p‖ ^ 2 : ℝ) : ℂ) := by
  rw [mean_mul x hx hP]; push_cast
  exact Finset.sum_congr rfl fun p _ => by rw [Complex.mul_conj']

lemma mean_sq_ge {x : Alg} (hx : IsR x) (P : Finset ℂ) : ∑ p ∈ P, ‖x.coeff p‖ ^ 2 ≤ ((x * x).coeff 0).re := by
  classical
  rw [mean_sq hx (P := P ∪ x.coeff.support) Finset.subset_union_right, Complex.ofReal_re]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => by positivity

lemma mean_sq_nonneg {x : Alg} (hx : IsR x) : 0 ≤ ((x * x).coeff 0).re := by simpa using mean_sq_ge hx ∅

lemma M4_eq (S : Finset ℂ) (a : ℂ → ℂ) : M4 S a = ((pol S a * pol S a) * (pol S a * pol S a)).coeff 0 := by
  classical
  have e : (pol S a * pol S a) * (pol S a * pol S a) = ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S,
      AddMonoidAlgebra.single (k + l + m + n) (a k * a l * a m * a n) := by
    rw [pol, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [AddMonoidAlgebra.single_mul_single]
    congr 1 <;> ring
  rw [e, M4]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single_apply]

/-! ### Isolated triads -/

/-- The structure of the set of wave vectors established in Steps 1–3. -/
structure TriadSet (N : Finset ℂ) : Prop where
  neg : ∀ k ∈ N, -k ∈ N
  zero : (0 : ℂ) ∉ N
  two : ∀ k ∈ N, k + k ∉ N
  uniq : ∀ k ∈ N, ∀ l ∈ N, ∀ m ∈ N, ∀ l' ∈ N, ∀ m' ∈ N, k + l + m = 0 → k + l' + m' = 0 → l' = l ∨ l' = m
  indep : ∀ k ∈ N, ∀ l ∈ N, ∀ m ∈ N, k + l + m = 0 → ∀ n₁ n₂ : ℤ, (n₁ : ℂ) * k + n₂ * l = 0 → n₁ = 0 ∧ n₂ = 0
  closed : ∀ k ∈ N, ∀ l ∈ N, ∀ m ∈ N, k + l + m = 0 → ∀ n₁ n₂ : ℤ, |n₁| ≤ 3 → |n₂| ≤ 3 →
    (n₁ : ℂ) * k + n₂ * l ∈ N → (n₁, n₂) ∈ ({(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)} : Finset (ℤ × ℤ))

def tN : Fin 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]

set_option maxHeartbeats 4000000 in
lemma hex_m4 (α : Fin 6 → ℂ) : ∑ i, ∑ j, ∑ r, ∑ s, (if tN i + tN j + tN r + tN s = 0 then α i * α j * α r * α s else 0)
    = 6 * (α 0 * α 3 + α 1 * α 4 + α 2 * α 5) ^ 2 + 12 * (α 0 * α 3 * α 1 * α 4 + α 1 * α 4 * α 2 * α 5 + α 0 * α 3 * α 2 * α 5) := by
  simp only [Fin.sum_univ_six]
  simp [tN]
  ring

/-- the six vectors of a triad -/
noncomputable def tv (k l : ℂ) (i : Fin 6) : ℂ := (tN i).1 * k + (tN i).2 * l
noncomputable def hx (k l : ℂ) : Finset ℂ := Finset.univ.image (tv k l)

lemma tv_eq (k l : ℂ) : tv k l = ![k, l, -k - l, -k, -l, k + l] := by
  funext i; fin_cases i <;> simp [tv, tN]; ring

lemma mem_hx {k l q : ℂ} : q ∈ hx k l ↔ q = k ∨ q = l ∨ q = -k - l ∨ q = -k ∨ q = -l ∨ q = k + l := by
  rw [hx, tv_eq, Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩; fin_cases i <;> simp
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, Finset.mem_univ _, h.symm⟩
    · exact ⟨1, Finset.mem_univ _, h.symm⟩
    · exact ⟨2, Finset.mem_univ _, h.symm⟩
    · exact ⟨3, Finset.mem_univ _, h.symm⟩
    · exact ⟨4, Finset.mem_univ _, h.symm⟩
    · exact ⟨5, Finset.mem_univ _, h.symm⟩

section
variable {N : Finset ℂ} (hN : TriadSet N) {a : ℂ → ℂ} (ha : ∀ k, a (-k) = (starRingEnd ℂ) (a k))
include hN

lemma TriadSet.tv_inj {k l m : ℂ} (hk : k ∈ N) (hl : l ∈ N) (hm : m ∈ N) (h : k + l + m = 0) :
    Function.Injective (tv k l) := by
  intro i j hij
  have h1 : (((tN i).1 - (tN j).1 : ℤ) : ℂ) * k + (((tN i).2 - (tN j).2 : ℤ) : ℂ) * l = 0 := by
    unfold tv at hij; push_cast; linear_combination hij
  obtain ⟨h2, h3⟩ := hN.indep k hk l hl m hm h _ _ h1
  have h4 : tN i = tN j := Prod.ext (by omega) (by omega)
  have h5 : ∀ i j : Fin 6, tN i = tN j → i = j := by decide
  exact h5 i j h4

lemma TriadSet.hx_sub {k l m : ℂ} (hk : k ∈ N) (hl : l ∈ N) (hm : m ∈ N) (h : k + l + m = 0) : hx k l ⊆ N := by
  intro q hq
  have e : m = -k - l := by linear_combination h
  rcases mem_hx.1 hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hk
  · exact hl
  · rwa [← e]
  · exact hN.neg _ hk
  · exact hN.neg _ hl
  · have := hN.neg _ hm; rwa [e, show -(-k - l) = k + l by ring] at this

lemma sum_hx {M : Type*} [AddCommMonoid M] {k l m : ℂ} (hk : k ∈ N) (hl : l ∈ N) (hm : m ∈ N) (h : k + l + m = 0) (f : ℂ → M) :
    ∑ q ∈ hx k l, f q = ∑ i, f (tv k l i) := by
  rw [hx, Finset.sum_image fun i _ j _ e => hN.tv_inj hk hl hm h e]

include ha

/-- the fourth moment of one triad -/
lemma M4_hx {k l m : ℂ} (hk : k ∈ N) (hl : l ∈ N) (hm : m ∈ N) (h : k + l + m = 0) :
    M4 (hx k l) a = ((6 * (‖a k‖ ^ 2 + ‖a l‖ ^ 2 + ‖a m‖ ^ 2) ^ 2 + 12 * (‖a k‖ ^ 2 * ‖a l‖ ^ 2 + ‖a l‖ ^ 2 * ‖a m‖ ^ 2
      + ‖a k‖ ^ 2 * ‖a m‖ ^ 2) : ℝ) : ℂ) := by
  have e : m = -k - l := by linear_combination h
  rw [M4]
  simp only [sum_hx hN hk hl hm h]
  have h1 : ∀ i j r s, (tv k l i + tv k l j + tv k l r + tv k l s = 0) ↔ tN i + tN j + tN r + tN s = 0 := by
    intro i j r s
    have e1 : tv k l i + tv k l j + tv k l r + tv k l s
        = (((tN i + tN j + tN r + tN s).1 : ℤ) : ℂ) * k + (((tN i + tN j + tN r + tN s).2 : ℤ) : ℂ) * l := by
      simp only [tv, Prod.fst_add, Prod.snd_add]; push_cast; ring
    rw [e1]
    constructor
    · intro h2
      obtain ⟨h3, h4⟩ := hN.indep k hk l hl m hm h _ _ h2
      exact Prod.ext h3 h4
    · intro h2; rw [h2]; simp
  simp only [h1]
  rw [hex_m4 fun i => a (tv k l i)]
  have c0 : a (tv k l 0) * a (tv k l 3) = ((‖a k‖ ^ 2 : ℝ) : ℂ) := by
    rw [tv_eq]; change a k * a (-k) = _; rw [ha, Complex.mul_conj']; push_cast; rfl
  have c1 : a (tv k l 1) * a (tv k l 4) = ((‖a l‖ ^ 2 : ℝ) : ℂ) := by
    rw [tv_eq]; change a l * a (-l) = _; rw [ha, Complex.mul_conj']; push_cast; rfl
  have c2 : a (tv k l 2) * a (tv k l 5) = ((‖a m‖ ^ 2 : ℝ) : ℂ) := by
    rw [tv_eq]; change a (-k - l) * a (k + l) = _
    rw [← e, show k + l = -m by rw [e]; ring, ha, Complex.mul_conj']; push_cast; rfl
  push_cast at c0 c1 c2 ⊢
  rw [← c0, ← c1, ← c2]; ring

/-- the square of the polynomial -/
lemma sq_triad {k l m : ℂ} (hk : k ∈ N) (hl : l ∈ N) (hm : m ∈ N) (h : k + l + m = 0) :
    ‖(pol N a * pol N a).coeff m‖ ^ 2 = 4 * (‖a k‖ ^ 2 * ‖a l‖ ^ 2) := by
  classical
  have hR : IsR (pol N a) := isR_pol ⟨hN.neg, ha⟩
  have h0 : ‖(pol N a * pol N a).coeff m‖ = ‖(pol N a * pol N a).coeff (-m)‖ := by
    rw [isR_iff.1 (hR.mul hR), RCLike.norm_conj]
  have hkl : k ≠ l := by
    rintro rfl
    refine hN.two k hk ?_
    have := hN.neg _ hm; rwa [show -m = k + k by linear_combination -h] at this
  have h1 : (pol N a * pol N a).coeff (-m) = a k * a l + a l * a k := by
    rw [pol_mul_coeff, Finset.sum_eq_add k l hkl]
    · congr 1
      · rw [Finset.sum_eq_single l]
        · rw [if_pos (by linear_combination h)]
        · intro b _ hb; rw [if_neg]; intro h2; exact hb (by linear_combination h2 - h)
        · intro h2; exact absurd hl h2
      · rw [Finset.sum_eq_single k]
        · rw [if_pos (by linear_combination h)]
        · intro b _ hb; rw [if_neg]; intro h2; exact hb (by linear_combination h2 - h)
        · intro h2; exact absurd hk h2
    · intro p hp ⟨hp1, hp2⟩
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [if_neg]
      intro h2
      rcases hN.uniq m hm k hk l hl p hp q hq (by linear_combination h) (by linear_combination h2) with h3 | h3
      · exact hp1 h3
      · exact hp2 h3
    · intro h2; exact absurd hk h2
    · intro h2; exact absurd hl h2
  rw [h0, h1, mul_comm (a l), ← two_mul, norm_mul, norm_mul, Complex.norm_ofNat]; ring

lemma sq_iso {p : ℂ} (hp : ∀ k ∈ N, ∀ l ∈ N, p + k + l ≠ 0) : (pol N a * pol N a).coeff p = 0 := by
  rw [pol_mul_coeff]
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l hl => ?_
  rw [if_neg]
  intro h
  exact hp (-k) (hN.neg k hk) (-l) (hN.neg l hl) (by linear_combination -h)

omit ha in
lemma sq_zero' : (pol N a * pol N a).coeff 0 = ∑ k ∈ N, a k * a (-k) := by
  rw [pol_mul_coeff]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_eq_single (-k)]
  · rw [if_pos (by ring)]
  · intro b _ hb; rw [if_neg]; intro h2; exact hb (by linear_combination h2)
  · intro h2; exact absurd (hN.neg k hk) h2

lemma sq_zero : (pol N a * pol N a).coeff 0 = ((M2 N a : ℝ) : ℂ) := by
  rw [sq_zero' hN, M2]; push_cast
  exact Finset.sum_congr rfl fun k _ => by rw [ha, Complex.mul_conj']

/-! ### Classes -/
omit hN ha in
open Classical in
/-- the triad (or pair) of a wave vector -/
noncomputable def cls (N : Finset ℂ) (p : ℂ) : Finset ℂ := N.filter fun k => k = p ∨ k = -p ∨ p + k ∈ N ∨ p - k ∈ N

omit ha in
lemma cls_triad {k l m : ℂ} (hk : k ∈ N) (hl : l ∈ N) (hm : m ∈ N) (h : k + l + m = 0) : cls N k = hx k l := by
  have e : m = -k - l := by linear_combination h
  have hkl : k + l ∈ N := by have := hN.neg _ hm; rwa [show -m = k + l by linear_combination -h] at this
  ext q
  rw [cls, Finset.mem_filter, mem_hx]
  constructor
  · rintro ⟨hq, h1 | h1 | h1 | h1⟩
    · left; exact h1
    · right; right; right; left; exact h1
    · rcases hN.uniq k hk l hl m hm q hq (-(k + q)) (hN.neg _ h1) h (by ring) with h2 | h2
      · right; left; exact h2
      · right; right; left; rw [h2, e]
    · rcases hN.uniq k hk l hl m hm (-q) (hN.neg _ hq) (-(k - q)) (hN.neg _ h1) h (by ring) with h2 | h2
      · right; right; right; right; left; rw [← h2]; ring
      · right; right; right; right; right; linear_combination -h2 - h
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨hk, Or.inl rfl⟩
    · exact ⟨hl, Or.inr (Or.inr (Or.inl hkl))⟩
    · refine ⟨by rwa [← e], Or.inr (Or.inr (Or.inl ?_))⟩
      have := hN.neg _ hl; rwa [show -l = k + (-k - l) by ring] at this
    · exact ⟨hN.neg _ hk, Or.inr (Or.inl rfl)⟩
    · refine ⟨hN.neg _ hl, Or.inr (Or.inr (Or.inr ?_))⟩
      rwa [sub_neg_eq_add]
    · refine ⟨hkl, Or.inr (Or.inr (Or.inr ?_))⟩
      have := hN.neg _ hl; rwa [show -l = k - (k + l) by ring] at this

omit ha in
lemma cls_iso {p : ℂ} (hpN : p ∈ N) (hp : ∀ k ∈ N, ∀ l ∈ N, p + k + l ≠ 0) : cls N p = {p, -p} := by
  ext q
  rw [cls, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, h1 | h1 | h1 | h1⟩
    · left; exact h1
    · right; exact h1
    · exact absurd (by ring) (hp q hq _ (hN.neg _ h1))
    · exact absurd (by ring) (hp _ (hN.neg _ hq) _ (hN.neg _ h1))
  · rintro (rfl | rfl)
    · exact ⟨hpN, Or.inl rfl⟩
    · exact ⟨hN.neg _ hpN, Or.inr (Or.inl rfl)⟩

omit hN ha in
lemma self_mem_cls {p : ℂ} (hp : p ∈ N) : p ∈ cls N p := by
  rw [cls, Finset.mem_filter]; exact ⟨hp, Or.inl rfl⟩

omit hN ha in
lemma perm6 {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : Prop} (h : (a1 → b1 ∨ b2 ∨ b3 ∨ b4 ∨ b5 ∨ b6)) (h2 : (a2 → b1 ∨ b2 ∨ b3 ∨ b4 ∨ b5 ∨ b6))
    (h3 : (a3 → b1 ∨ b2 ∨ b3 ∨ b4 ∨ b5 ∨ b6)) (h4 : (a4 → b1 ∨ b2 ∨ b3 ∨ b4 ∨ b5 ∨ b6)) (h5 : (a5 → b1 ∨ b2 ∨ b3 ∨ b4 ∨ b5 ∨ b6))
    (h6 : (a6 → b1 ∨ b2 ∨ b3 ∨ b4 ∨ b5 ∨ b6)) : (a1 ∨ a2 ∨ a3 ∨ a4 ∨ a5 ∨ a6) → (b1 ∨ b2 ∨ b3 ∨ b4 ∨ b5 ∨ b6) := by
  rintro (h' | h' | h' | h' | h' | h')
  exacts [h h', h2 h', h3 h', h4 h', h5 h', h6 h']

omit ha in
lemma cls_eq {p q : ℂ} (hp : p ∈ N) (hq : q ∈ cls N p) : cls N q = cls N p := by
  by_cases h : ∃ k ∈ N, ∃ l ∈ N, p + k + l = 0
  · obtain ⟨k, hk, l, hl, h⟩ := h
    have e : l = -p - k := by linear_combination h
    have hpk : p + k ∈ N := by have := hN.neg _ hl; rwa [show -l = p + k by linear_combination -h] at this
    rw [cls_triad hN hp hk hl h] at hq ⊢
    have key : ∀ q k', q ∈ N → k' ∈ N → -(q + k') ∈ N → hx q k' = hx p k → cls N q = hx p k := by
      intro q k' h1 h2 h3 h4
      rw [cls_triad hN h1 h2 h3 (by ring), h4]
    have np := hN.neg _ hp
    have nk := hN.neg _ hk
    have npk := hN.neg _ hpk
    rcases mem_hx.1 hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact key _ k hp hk npk rfl
    · refine key _ p hk hp (by rwa [add_comm]) ?_
      ext r; simp only [mem_hx]
      rw [show -q - p = -p - q by ring, add_comm q p]
      constructor <;> refine perm6 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h' <;> first | exact Or.inl h' | exact Or.inr (Or.inl h') | exact Or.inr (Or.inr (Or.inl h')) | exact Or.inr (Or.inr (Or.inr (Or.inl h'))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
    · refine key _ p (by rwa [← e]) hp (by rwa [show -(-p - k + p) = k by ring]) ?_
      ext r; simp only [mem_hx]
      rw [show -(-p - k) - p = k by ring, show -(-p - k) = p + k by ring, show -p - k + p = -k by ring]
      constructor <;> refine perm6 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h' <;> first | exact Or.inl h' | exact Or.inr (Or.inl h') | exact Or.inr (Or.inr (Or.inl h')) | exact Or.inr (Or.inr (Or.inr (Or.inl h'))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
    · refine key _ (-k) np nk (by rwa [show -(-p + -k) = p + k by ring]) ?_
      ext r; simp only [mem_hx]
      rw [show -(-p) - (-k) = p + k by ring, neg_neg, neg_neg, show -p + -k = -p - k by ring]
      constructor <;> refine perm6 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h' <;> first | exact Or.inl h' | exact Or.inr (Or.inl h') | exact Or.inr (Or.inr (Or.inl h')) | exact Or.inr (Or.inr (Or.inr (Or.inl h'))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
    · refine key _ (-p) nk np (by rwa [show -(-k + -p) = p + k by ring]) ?_
      ext r; simp only [mem_hx]
      rw [show -(-k) - (-p) = p + k by ring, neg_neg, neg_neg, show -k + -p = -p - k by ring]
      constructor <;> refine perm6 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h' <;> first | exact Or.inl h' | exact Or.inr (Or.inl h') | exact Or.inr (Or.inr (Or.inl h')) | exact Or.inr (Or.inr (Or.inr (Or.inl h'))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
    · refine key _ (-p) hpk np (by rwa [show -(p + k + -p) = -k by ring]) ?_
      ext r; simp only [mem_hx]
      rw [show -(p + k) - (-p) = -k by ring, neg_neg, show -(p + k) = -p - k by ring, show p + k + -p = k by ring]
      constructor <;> refine perm6 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h' <;> first | exact Or.inl h' | exact Or.inr (Or.inl h') | exact Or.inr (Or.inr (Or.inl h')) | exact Or.inr (Or.inr (Or.inr (Or.inl h'))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
  · push Not at h
    rw [cls_iso hN hp h] at hq ⊢
    rw [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact cls_iso hN hp h
    · rw [cls_iso hN (hN.neg _ hp), neg_neg, Finset.pair_comm]
      intro k hk l hl h2
      exact h _ (hN.neg _ hk) _ (hN.neg _ hl) (by linear_combination -h2)

omit ha in
/-- sums over classes -/
lemma sum_cls (g : ℂ → ℝ) : ∑ p ∈ N, g p = ∑ B ∈ N.image (cls N), ∑ p ∈ B, g p := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem (cls N) hp) g]
  refine Finset.sum_congr rfl fun B hB => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hB
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; rw [← h2]; exact self_mem_cls h1
  · intro h1
    have h2 : p ∈ N := by rw [cls, Finset.mem_filter] at h1; exact h1.1
    exact ⟨h2, cls_eq hN hq h1⟩

/-- `|û²(p)|²` -/
noncomputable def sqc (N : Finset ℂ) (a : ℂ → ℂ) (p : ℂ) : ℝ := ‖(pol N a * pol N a).coeff p‖ ^ 2

omit hN ha in
lemma sqc_nonneg (p : ℂ) : 0 ≤ sqc N a p := by unfold sqc; positivity

lemma class_triad {k l m : ℂ} (hk : k ∈ N) (hl : l ∈ N) (hm : m ∈ N) (h : k + l + m = 0) :
    ∑ q ∈ hx k l, ‖a q‖ ^ 2 = 2 * (‖a k‖ ^ 2 + ‖a l‖ ^ 2 + ‖a m‖ ^ 2) ∧
    ∑ q ∈ hx k l, sqc N a q = 8 * (‖a k‖ ^ 2 * ‖a l‖ ^ 2 + ‖a l‖ ^ 2 * ‖a m‖ ^ 2 + ‖a k‖ ^ 2 * ‖a m‖ ^ 2) := by
  have e : m = -k - l := by linear_combination h
  have e' : k + l = -m := by linear_combination h
  have hR : IsR (pol N a) := isR_pol ⟨hN.neg, ha⟩
  have n1 : ∀ p, ‖a (-p)‖ = ‖a p‖ := fun p => by rw [ha, RCLike.norm_conj]
  have n2 : ∀ p, sqc N a (-p) = sqc N a p := fun p => by rw [sqc, isR_iff.1 (hR.mul hR), RCLike.norm_conj, sqc]
  have t1 : sqc N a m = 4 * (‖a k‖ ^ 2 * ‖a l‖ ^ 2) := sq_triad hN ha hk hl hm h
  have t2 : sqc N a k = 4 * (‖a l‖ ^ 2 * ‖a m‖ ^ 2) := sq_triad hN ha hl hm hk (by linear_combination h)
  have t3 : sqc N a l = 4 * (‖a m‖ ^ 2 * ‖a k‖ ^ 2) := sq_triad hN ha hm hk hl (by linear_combination h)
  have s : ∀ f : ℂ → ℝ, ∑ q ∈ hx k l, f q = f k + f l + f m + f (-k) + f (-l) + f (-m) := by
    intro f
    rw [sum_hx hN hk hl hm h, tv_eq, Fin.sum_univ_six, ← e, e']; rfl
  constructor
  · rw [s]; simp only [n1]; ring
  · rw [s]; simp only [n2, t1, t2, t3]; ring

/-- `T_b ≤ (2/3) M_b²` -/
lemma class_le {B : Finset ℂ} (hB : B ∈ N.image (cls N)) :
    3 * ∑ q ∈ B, sqc N a q ≤ 2 * (∑ q ∈ B, ‖a q‖ ^ 2) ^ 2 := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hB
  by_cases h : ∃ k ∈ N, ∃ l ∈ N, p + k + l = 0
  · obtain ⟨k, hk, l, hl, h⟩ := h
    rw [cls_triad hN hp hk hl h]
    obtain ⟨h1, h2⟩ := class_triad hN ha hp hk hl h
    rw [h1, h2]
    nlinarith [sq_nonneg (‖a p‖ ^ 2 - ‖a k‖ ^ 2), sq_nonneg (‖a k‖ ^ 2 - ‖a l‖ ^ 2), sq_nonneg (‖a p‖ ^ 2 - ‖a l‖ ^ 2)]
  · push Not at h
    rw [cls_iso hN hp h]
    have h0 : ∑ q ∈ ({p, -p} : Finset ℂ), sqc N a q = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.mem_insert, Finset.mem_singleton] at hq
      have h1 : sqc N a p = 0 := by rw [sqc, sq_iso hN ha h]; simp
      have hR : IsR (pol N a) := isR_pol ⟨hN.neg, ha⟩
      rcases hq with rfl | rfl
      · exact h1
      · rw [sqc, isR_iff.1 (hR.mul hR), RCLike.norm_conj, ← sqc, h1]
    rw [h0, mul_zero]; positivity

/-- `m₄ ≥ m₂² + T` -/
lemma m4_ge : M2 N a ^ 2 + ∑ p ∈ N, sqc N a p ≤ (M4 N a).re := by
  classical
  have hR : IsR (pol N a) := isR_pol ⟨hN.neg, ha⟩
  rw [M4_eq]
  refine le_trans (le_of_eq ?_) (mean_sq_ge (hR.mul hR) (insert 0 N))
  rw [Finset.sum_insert hN.zero, sq_zero hN ha, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl

set_option maxHeartbeats 1000000 in
/-- `m₄ ≥ m₄(u_b) + (𝔼 v²)² + Σ_{b' ≠ b} T_{b'}` -/
lemma m4_ge_triad {k l m : ℂ} (hk : k ∈ N) (hl : l ∈ N) (hm : m ∈ N) (h : k + l + m = 0) :
    (M4 (hx k l) a).re + (M2 N a - M2 (hx k l) a) ^ 2 + (∑ p ∈ N, sqc N a p - ∑ p ∈ hx k l, sqc N a p) ≤ (M4 N a).re := by
  classical
  set b := hx k l with hb
  have hsub : b ⊆ N := hN.hx_sub hk hl hm h
  set b' := N \ b with hb'
  have hbneg : ∀ q ∈ b, -q ∈ b := by
    intro q hq
    rw [hb, mem_hx] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · right; right; right; left; rfl
    · right; right; right; right; left; rfl
    · right; right; right; right; right; ring
    · left; ring
    · right; left; ring
    · right; right; left; ring
  have hb'neg : ∀ q ∈ b', -q ∈ b' := by
    intro q hq
    rw [hb', Finset.mem_sdiff] at hq ⊢
    exact ⟨hN.neg _ hq.1, fun h1 => hq.2 (by simpa using hbneg _ h1)⟩
  have R1 : IsR (pol b a) := isR_pol ⟨hbneg, ha⟩
  have R2 : IsR (pol b' a) := isR_pol ⟨hb'neg, ha⟩
  have R : IsR (pol N a) := isR_pol ⟨hN.neg, ha⟩
  have hu : pol N a = pol b a + pol b' a := by
    rw [pol, pol, pol, hb', add_comm, Finset.sum_sdiff hsub]
  -- combinations of three elements of `b`
  have comb : ∀ q ∈ b, ∃ i, q = tv k l i := fun q hq => by
    rw [hb, hx, Finset.mem_image] at hq; obtain ⟨i, _, hi⟩ := hq; exact ⟨i, hi.symm⟩
  have three : ∀ i j r : Fin 6, tv k l i + tv k l j + tv k l r ∈ N → tv k l i + tv k l j + tv k l r ∈ b := by
    intro i j r h1
    have e : tv k l i + tv k l j + tv k l r = (((tN i + tN j + tN r).1 : ℤ) : ℂ) * k + (((tN i + tN j + tN r).2 : ℤ) : ℂ) * l := by
      simp only [tv, Prod.fst_add, Prod.snd_add]; push_cast; ring
    have bd : ∀ i j r : Fin 6, |(tN i + tN j + tN r).1| ≤ 3 ∧ |(tN i + tN j + tN r).2| ≤ 3 := by decide
    rw [e] at h1
    have h2 := hN.closed k hk l hl m hm h _ _ (bd i j r).1 (bd i j r).2 h1
    rw [e, hb, mem_hx]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h2
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
    · left; push_cast; ring
    · right; left; push_cast; ring
    · right; right; left; push_cast; ring
    · right; right; right; left; push_cast; ring
    · right; right; right; right; left; push_cast; ring
    · right; right; right; right; right; push_cast; ring
  set Pp : Finset ℂ := (b ×ˢ b).image fun z => z.1 + z.2 with hPp
  -- frequencies of `u_b²` are not frequencies of `u_b v`
  have cross : ∀ p ∈ Pp, (pol b a * pol b' a).coeff p = 0 := by
    intro p hp
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hxy
    rw [pol_mul_coeff]
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun w hw => ?_
    rw [if_neg]
    intro h1
    rw [hb', Finset.mem_sdiff] at hw
    apply hw.2
    obtain ⟨i, hi⟩ := comb x hx
    obtain ⟨j, hj⟩ := comb y hy
    obtain ⟨r, hr⟩ := comb (-z) (hbneg z hz)
    have h2 : w = tv k l i + tv k l j + tv k l r := by rw [← hi, ← hj, ← hr]; simp only at h1; linear_combination h1
    rw [h2]; exact three i j r (by rw [← h2]; exact hw.1)
  have disj : Disjoint Pp b' := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hxy
    rw [hb', Finset.mem_sdiff] at hp'
    apply hp'.2
    -- `x` is a sum of two elements of `b`
    obtain ⟨i, hi⟩ := comb x hx
    obtain ⟨r, hr⟩ := comb y hy
    have split : ∀ i : Fin 6, ∃ j r : Fin 6, tN j + tN r = tN i := by decide
    obtain ⟨j, s, hjs⟩ := split i
    have h3 : tv k l i = tv k l j + tv k l s := by
      simp only [tv, ← hjs, Prod.fst_add, Prod.snd_add]; push_cast; ring
    have h2 : x + y = tv k l j + tv k l s + tv k l r := by rw [hi, hr, h3]
    have h4 := hp'.1
    simp only at h4 ⊢
    rw [h2] at h4 ⊢; exact three j s r h4
  have hsuppA : (pol b a * pol b a).coeff.support ⊆ Pp := by
    intro p hp
    by_contra h1
    apply Finsupp.mem_support_iff.1 hp
    rw [pol_mul_coeff]
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun w hw => ?_
    rw [if_neg]
    intro h2
    exact h1 (Finset.mem_image.2 ⟨(z, w), Finset.mem_product.2 ⟨hz, hw⟩, h2⟩)
  set A := pol b a * pol b a with hA
  set V := pol b' a * pol b' a with hV
  have RA : IsR A := R1.mul R1
  have RV : IsR V := R2.mul R2
  have hw : ∀ p ∈ Pp, (pol N a * pol N a).coeff p = A.coeff p + V.coeff p := by
    intro p hp
    have e1 : pol N a * pol N a = A + V + (pol b a * pol b' a + pol b a * pol b' a) := by
      rw [hu, hA, hV, add_mul, mul_add, mul_add, mul_comm (pol b' a) (pol b a)]; abel
    rw [e1, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, Finsupp.add_apply, cross p hp]; simp
  rw [M4_eq N]
  refine le_trans ?_ (mean_sq_ge (R.mul R) (Pp ∪ b'))
  rw [Finset.sum_union disj]
  have e2 : ∑ p ∈ N, sqc N a p - ∑ p ∈ b, sqc N a p = ∑ p ∈ b', ‖(pol N a * pol N a).coeff p‖ ^ 2 := by
    rw [hb', ← Finset.sum_sdiff hsub]; simp only [sqc]; ring
  rw [e2]
  refine add_le_add_left ?_ _
  have e3 : ∑ p ∈ Pp, ‖(pol N a * pol N a).coeff p‖ ^ 2
      = ∑ p ∈ Pp, ‖A.coeff p‖ ^ 2 + 2 * (∑ p ∈ Pp, A.coeff p * (starRingEnd ℂ) (V.coeff p)).re + ∑ p ∈ Pp, ‖V.coeff p‖ ^ 2 := by
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hw p hp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; ring
  have e4 : (∑ p ∈ Pp, ‖A.coeff p‖ ^ 2 : ℝ) = (M4 b a).re := by
    rw [M4_eq, mean_sq RA hsuppA, Complex.ofReal_re]
  have e5 : ∑ p ∈ Pp, A.coeff p * (starRingEnd ℂ) (V.coeff p) = ((pol b a * pol b' a) * (pol b a * pol b' a)).coeff 0 := by
    rw [← mean_mul A RV hsuppA, hA, hV, mul_mul_mul_comm]
  have e6 : (M2 N a - M2 b a) ^ 2 ≤ ∑ p ∈ Pp, ‖V.coeff p‖ ^ 2 := by
    have hkb : k ∈ b := by rw [hb, mem_hx]; left; rfl
    have h0 : (0 : ℂ) ∈ Pp := by
      have h1 := Finset.mem_image_of_mem (fun z : ℂ × ℂ => z.1 + z.2) (a := (k, -k)) (Finset.mem_product.2 ⟨hkb, hbneg k hkb⟩)
      rwa [show (k, -k).1 + (k, -k).2 = (0 : ℂ) from add_neg_cancel k] at h1
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun p => ‖V.coeff p‖ ^ 2) (fun p _ => by positivity) h0)
    have h1 : V.coeff 0 = ((M2 N a - M2 b a : ℝ) : ℂ) := by
      rw [hV, pol_mul_coeff]
      have h2 : M2 N a - M2 b a = ∑ q ∈ b', ‖a q‖ ^ 2 := by
        rw [M2, M2, hb', ← Finset.sum_sdiff hsub]; ring
      rw [h2]; push_cast
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.sum_eq_single (-q)]
      · rw [if_pos (by ring), ha, Complex.mul_conj']
      · intro c _ hc; rw [if_neg]; intro h2; exact hc (by linear_combination h2)
      · intro h2; exact absurd (hb'neg q hq) h2
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e7 := mean_sq_nonneg (R1.mul R2)
  rw [e3, e4, e5]; linarith

/-- the quartic moment controls the resonant part of the square -/
theorem triads_le : 141 * ∑ p ∈ N, sqc N a p ≤ 40 * (M4 N a).re := by
  classical
  set 𝓑 := N.image (cls N) with hB
  set M : Finset ℂ → ℝ := fun B => ∑ q ∈ B, ‖a q‖ ^ 2 with hM
  set T : Finset ℂ → ℝ := fun B => ∑ q ∈ B, sqc N a q with hT
  have m2 : M2 N a = ∑ B ∈ 𝓑, M B := sum_cls hN fun q => ‖a q‖ ^ 2
  have t : ∑ p ∈ N, sqc N a p = ∑ B ∈ 𝓑, T B := sum_cls hN (sqc N a)
  have M0 : ∀ B, 0 ≤ M B := fun B => Finset.sum_nonneg fun _ _ => by positivity
  have T0 : ∀ B, 0 ≤ T B := fun B => Finset.sum_nonneg fun _ _ => sqc_nonneg _
  have TM : ∀ B ∈ 𝓑, 3 * T B ≤ 2 * M B ^ 2 := fun B h => class_le hN ha h
  have g1 := m4_ge hN ha
  by_cases hne : 𝓑.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [t, hne, Finset.sum_empty] at g1 ⊢
    nlinarith [sq_nonneg (M2 N a)]
  obtain ⟨B, hBm, hmax⟩ := Finset.exists_max_image 𝓑 M hne
  set R := ∑ B' ∈ 𝓑.erase B, M B' with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => M0 _
  have m2' : M2 N a = M B + R := by rw [m2, ← Finset.add_sum_erase _ _ hBm]
  have t' : ∑ p ∈ N, sqc N a p = T B + ∑ B' ∈ 𝓑.erase B, T B' := by rw [t, ← Finset.add_sum_erase _ _ hBm]
  set T' := ∑ B' ∈ 𝓑.erase B, T B' with hT'
  have s1 : ∑ B' ∈ 𝓑.erase B, M B' ^ 2 ≤ M B * R := by
    rw [hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun B' h => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hmax B' (Finset.mem_of_mem_erase h)) (M0 _)
  have s2 : ∑ B' ∈ 𝓑.erase B, M B' ^ 2 ≤ R * R := by
    conv_rhs => rw [hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun B' h => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := M) (fun _ _ => M0 _) h) (M0 _)
  have s3 : 3 * T' ≤ 2 * ∑ B' ∈ 𝓑.erase B, M B' ^ 2 := by
    rw [hT', Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun B' h => TM B' (Finset.mem_of_mem_erase h)
  have s4 := TM B hBm
  have hMB := M0 B
  rw [t', m2'] at g1
  rw [t']
  by_cases h7 : 3 * M B ≤ 7 * R
  · -- no dominating triad
    have key : 101 * (2 * (M B ^ 2 + ∑ B' ∈ 𝓑.erase B, M B' ^ 2)) ≤ 120 * (M B + R) ^ 2 := by
      rcases le_total R (M B) with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h7), mul_nonneg hR0 (sub_nonneg.2 h)]
      · nlinarith [mul_nonneg hMB (sub_nonneg.2 h), mul_nonneg hR0 (sub_nonneg.2 h)]
    nlinarith
  · push Not at h7
    obtain ⟨p, hp, hpB⟩ := Finset.mem_image.1 hBm
    by_cases h : ∃ k ∈ N, ∃ l ∈ N, p + k + l = 0
    · obtain ⟨k, hk, l, hl, h⟩ := h
      have e1 : B = hx p k := by rw [← hpB, cls_triad hN hp hk hl h]
      have g2 := m4_ge_triad hN ha hp hk hl h
      have g3 := congrArg Complex.re (M4_hx hN ha hp hk hl h)
      rw [Complex.ofReal_re] at g3
      obtain ⟨c1, c2⟩ := class_triad hN ha hp hk hl h
      have c3 : M2 (hx p k) a = M B := by rw [e1]; rfl
      have c4 : ∑ q ∈ hx p k, sqc N a q = T B := by rw [e1]
      rw [← e1] at c1 c2
      change M B = _ at c1
      change T B = _ at c2
      have g4 : (M4 (hx p k) a).re = 3 / 2 * (M B ^ 2 + T B) := by rw [g3, c1, c2]; ring
      rw [g4, m2', c3, c4, t'] at g2
      nlinarith [mul_nonneg hR0 (sub_nonneg.2 h7.le), mul_nonneg hMB (sub_nonneg.2 h7.le)]
    · push Not at h
      have h0 : T B = 0 := by
        rw [← hpB, cls_iso hN hp h]
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [Finset.mem_insert, Finset.mem_singleton] at hq
        have h1 : sqc N a p = 0 := by rw [sqc, sq_iso hN ha h]; simp
        have hR : IsR (pol N a) := isR_pol ⟨hN.neg, ha⟩
        rcases hq with rfl | rfl
        · exact h1
        · rw [sqc, isR_iff.1 (hR.mul hR), RCLike.norm_conj, ← sqc, h1]
      nlinarith [mul_nonneg hR0 (sub_nonneg.2 h7.le), mul_nonneg hMB (sub_nonneg.2 h7.le)]

/-- **Proposition 9.3** (algebraic part): `m₃² ≤ (40/141) m₂ m₄`. -/
theorem m3_sq_le : 141 * (M3 N a).re ^ 2 ≤ 40 * (M2 N a * (M4 N a).re) := by
  have hR : IsR (pol N a) := isR_pol ⟨hN.neg, ha⟩
  have h1 : M3 N a = ∑ p ∈ N, a (-p) * (pol N a * pol N a).coeff p := by
    rw [M3]
    refine Finset.sum_nbij' (fun p => -p) (fun p => -p) (fun p hp => hN.neg _ hp) (fun p hp => hN.neg _ hp)
      (fun p _ => neg_neg p) (fun p _ => neg_neg p) (fun p _ => ?_)
    rw [neg_neg, pol_mul_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 : (p + k + l = 0) ↔ (k + l = -p) := ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    simp only [h3]
    split_ifs <;> ring
  have h2 : |(M3 N a).re| ≤ ∑ p ∈ N, ‖a p‖ * ‖(pol N a * pol N a).coeff p‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, ha, RCLike.norm_conj]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq N (fun p => ‖a p‖) fun p => ‖(pol N a * pol N a).coeff p‖
  have h4 : (M3 N a).re ^ 2 ≤ M2 N a * ∑ p ∈ N, sqc N a p := by
    refine le_trans ?_ h3
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h5 := triads_le hN ha
  nlinarith [mul_le_mul_of_nonneg_left h5 (M2_nonneg N a)]

end

end Dodecagonal
