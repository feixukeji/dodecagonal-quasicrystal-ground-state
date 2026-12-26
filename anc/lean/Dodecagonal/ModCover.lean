import Dodecagonal.E1

/-! # Sums of two or three elements of `D` -/

namespace Dodecagonal
open OneStar

/-- number of representations of `s` as an ordered sum of `n` elements of `D` -/
def cnt (n : ℕ) (s : IV) : ℕ := (Finset.univ.filter fun d : Fin n → Fin 24 => ∑ j, Dvec (d j) = s).card

lemma sum_pi_succ {n : ℕ} {β : Type*} [AddCommMonoid β] (F : (Fin (n + 1) → Fin 24) → β) : ∑ d, F d = ∑ i, ∑ d : Fin n → Fin 24, F (Fin.cons i d) := by
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ => Fin 24).sum_comp]; rfl
lemma sum_pi_one {β : Type*} [AddCommMonoid β] (F : (Fin 1 → Fin 24) → β) : ∑ d, F d = ∑ i, F fun _ => i :=
  ((Equiv.funUnique (Fin 1) (Fin 24)).symm.sum_comp F).symm
lemma cnt_two (s : IV) : cnt 2 s = A2 s := by
  rw [cnt, Finset.card_filter, sum_pi_succ, A2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_pi_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]; rfl
lemma cnt_three (s : IV) : cnt 3 s = A3 s := by
  rw [cnt, Finset.card_filter, sum_pi_succ, A3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_pi_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_pi_one]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_three]; rfl

/-- `D`, `0` and the 600 other sums -/
def TT : Finset IV := Finset.univ.image Dvec ∪ Finset.univ.image ofr
lemma sum_two_images {α β : Type*} [Fintype α] [Fintype β] {f : α → IV} {g : β → IV} (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ a b, g b ≠ f a) (F : IV → ℕ) :
    ∑ s ∈ Finset.univ.image f ∪ Finset.univ.image g, F s = ∑ i, F (f i) + ∑ o, F (g o) := by
  have hd : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨o, -, ho⟩ := Finset.mem_image.1 h2
    exact h i o ho
  rw [Finset.sum_union hd, Finset.sum_image fun _ _ _ _ h => hf h, Finset.sum_image fun _ _ _ _ h => hg h]
lemma sum_ofr_nat (F : IV → ℕ) (h : ∀ s, F (mulζ s) = F s) : ∑ o, F (ofr o) = F 0 + 12 * ∑ i, F (rp i) := by
  have := sum_ofr (F := fun s => (F s : ℝ)) fun s => congrArg Nat.cast (h s)
  have h2 : ((∑ o, F (ofr o) : ℕ) : ℝ) = ((F 0 + 12 * ∑ i, F (rp i) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, this, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]; rfl
  exact Nat.cast_injective h2
lemma TT_sum (F : IV → ℕ) (h : ∀ s, F (mulζ s) = F s) : ∑ s ∈ TT, F s = ∑ i, F (Dvec i) + (F 0 + 12 * ∑ i, F (rp i)) :=
  (sum_two_images Dvec_injective ofr_inj (fun a b => ofr_ne_D b a) F).trans (congrArg _ (sum_ofr_nat F h))
lemma A2_D : ∀ i, A2 (Dvec i) = A2f (cdZ (Dvec i) + 17476).toNat := fun i => A2_eq ((by decide +kernel : ∀ i, Bd 3 (Dvec i)) i)
lemma A3_D : ∀ i, A3 (Dvec i) = A3f (cdZ (Dvec i) + 13107).toNat := fun i => A3_eq ((by decide +kernel : ∀ i, Bd 3 (Dvec i)) i)
lemma TT_A2 : ∑ s ∈ TT, A2 s = 24 ^ 2 := by
  rw [TT_sum A2 A2_rot, A2_zero]
  simp only [A2_D, rA_eq]
  decide +kernel
lemma TT_A3 : ∑ s ∈ TT, A3 s = 24 ^ 3 := by
  rw [TT_sum A3 A3_rot, A3_zero]
  simp only [A3_D, rB_eq]
  decide +kernel

lemma cover_gen (T : Finset IV) {n : ℕ} (h : ∑ s ∈ T, cnt n s = 24 ^ n) (d : Fin n → Fin 24) : ∑ j, Dvec (d j) ∈ T := by
  have h1 : ∑ s ∈ T, cnt n s = (Finset.univ.filter fun d : Fin n → Fin 24 => ∑ j, Dvec (d j) ∈ T).card := by
    refine Eq.trans ?_ (Finset.card_eq_sum_card_fiberwise (f := fun d : Fin n → Fin 24 => ∑ j, Dvec (d j)) (t := T) fun d hd => (Finset.mem_filter.1 hd).2).symm
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [cnt, Finset.filter_filter]
    congr 1; ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨by rw [h]; exact hs, h⟩, fun h => h.2⟩
  have h2 : (Finset.univ.filter fun d : Fin n → Fin 24 => ∑ j, Dvec (d j) ∈ T) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [← h1, h]; simp
  have h3 := Finset.mem_univ d
  rw [← h2] at h3
  exact (Finset.mem_filter.1 h3).2
/-- every sum of two or three elements of `D` is in `D`, zero, or one of the 600 listed frequencies -/
theorem cover2 (d : Fin 2 → Fin 24) : ∑ j, Dvec (d j) ∈ TT := cover_gen TT (by simp only [cnt_two]; exact TT_A2) d
theorem cover3 (d : Fin 3 → Fin 24) : ∑ j, Dvec (d j) ∈ TT := cover_gen TT (by simp only [cnt_three]; exact TT_A3) d
end Dodecagonal
