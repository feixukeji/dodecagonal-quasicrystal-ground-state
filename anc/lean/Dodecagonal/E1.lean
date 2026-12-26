import Dodecagonal.E1Data
import Dodecagonal.Exist

/-! # Theorem 1.2 (c), upper bound: the second-order term `e₁(t)` -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex Flow
open scoped ENNReal NNReal InnerProductSpace

/-! ### Rotation invariance -/

/-- the rotation by `π/6` on indices -/
def rotI (i : Fin 24) : Fin 24 := if h : i.1 < 12 then ⟨(i.1 + 1) % 12, by omega⟩ else ⟨(i.1 - 12 + 1) % 12 + 12, by omega⟩

lemma Dvec_rotI : ∀ i, Dvec (rotI i) = mulζ (Dvec i) := by decide +kernel
lemma rotI_bij : Function.Bijective rotI := by
  rw [Function.Bijective, and_iff_left_of_imp Finite.surjective_of_injective]; decide +kernel

lemma mulζ_add (u v : IV) : mulζ (u + v) = mulζ u + mulζ v := by
  apply toC_injective; rw [toC_mulζ, toC_add, toC_add, toC_mulζ, toC_mulζ]; ring
lemma mulζ_inj {u v : IV} : mulζ u = mulζ v ↔ u = v := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  apply toC_injective
  have := congrArg toC h
  rw [toC_mulζ, toC_mulζ] at this
  exact mul_left_cancel₀ ζ_ne_zero this

lemma A2_rot (s : IV) : A2 (mulζ s) = A2 s := by
  rw [A2, ← rotI_bij.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← rotI_bij.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Dvec_rotI, Dvec_rotI, ← mulζ_add]
  exact if_congr mulζ_inj rfl rfl

lemma A3_rot (s : IV) : A3 (mulζ s) = A3 s := by
  rw [A3, ← rotI_bij.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← rotI_bij.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← rotI_bij.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Dvec_rotI, Dvec_rotI, Dvec_rotI, ← mulζ_add, ← mulζ_add]
  exact if_congr mulζ_inj rfl rfl

lemma iter_inv {α : Type*} {F : IV → α} (h : ∀ s, F (mulζ s) = F s) (j : ℕ) (s : IV) : F (mulζ^[j] s) = F s := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', h, ih]

lemma mulζ_six (v : IV) : mulζ^[6] v = -v := by
  apply toC_injective; rw [toC_iterate, toC_neg, ζ_pow_six]; ring
lemma mulζ_mod (j : ℕ) (v : IV) : mulζ^[j % 12] v = mulζ^[j] v := by
  apply toC_injective; rw [toC_iterate, toC_iterate, ← pow_mod_orderOf ζ (j % 12), ← pow_mod_orderOf ζ j]
  congr 2
  exact Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one ζ_pow_twelve)

lemma A2_neg (s : IV) : A2 (-s) = A2 s := by rw [← mulζ_six, iter_inv A2_rot]
lemma A3_neg (s : IV) : A3 (-s) = A3 s := by rw [← mulζ_six, iter_inv A3_rot]

/-! ### The frequencies off `D` -/

/-- the parametrization of the sums of at most three elements of `D` outside `D ∪ {0}` -/
def orb (p : Fin 50 × Fin 12) : IV := mulζ^[p.2.1] (rp p.1)

/-- check that a list has no repetitions and avoids the bits of `m` -/
def chkNd : List ℕ → ℕ → Bool
  | [], _ => true
  | c :: l, m => !(m.testBit c) && chkNd l (m ||| 1 <<< c)

lemma chkNd_spec : ∀ (l : List ℕ) (m : ℕ), chkNd l m = true → l.Nodup ∧ ∀ c ∈ l, m.testBit c = false
  | [], _, _ => by simp
  | c :: l, m, h => by
    rw [chkNd, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := chkNd_spec l _ h.2
    have h3 : ∀ x ∈ l, m.testBit x = false ∧ x ≠ c := by
      intro x hx
      have := h2 x hx
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.one_shiftLeft, Nat.testBit_two_pow] at this
      exact ⟨this.1, fun h => by simp [h] at this⟩
    refine ⟨List.nodup_cons.2 ⟨fun hx => (h3 c hx).2 rfl, h1⟩, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact (h3 x hx).1

/-- the frequencies: `0` and the `600` others -/
def ofr : Option (Fin 50 × Fin 12) → IV
  | none => 0
  | some p => orb p

def ocd (v : IV) : ℕ := (cdZ v + 13107).toNat

lemma nd_check : chkNd (List.ofFn fun k : Fin (50 * 12) => ocd (orb (finProdFinEquiv.symm k)))
    (maskOf (ocd 0 :: List.ofFn fun i => ocd (Dvec i))) = true := by decide +kernel

lemma orb_inj : Function.Injective orb := by
  have h := (chkNd_spec _ _ nd_check).1
  rw [List.nodup_ofFn] at h
  intro p p' e
  have h1 : finProdFinEquiv p = finProdFinEquiv p' := h (by simp only [Equiv.symm_apply_apply, e])
  exact finProdFinEquiv.injective h1

lemma testBit_mask (l : List ℕ) {n : ℕ} (h : n ∈ l) : (maskOf l).testBit n = true := by
  have := tb_mask l n
  rw [if_pos h, tb] at this
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, this]; rfl

lemma orb_avoid (p : Fin 50 × Fin 12) {v : IV} (hv : ocd v ∈ ocd 0 :: List.ofFn fun i => ocd (Dvec i)) : orb p ≠ v := by
  intro h
  have h1 := (chkNd_spec _ _ nd_check).2 (ocd (orb p)) (by
    rw [List.mem_ofFn]; exact ⟨finProdFinEquiv p, by simp only [Equiv.symm_apply_apply]⟩)
  rw [h, testBit_mask _ hv] at h1
  exact absurd h1 (by decide)

lemma orb_ne_zero (p : Fin 50 × Fin 12) : orb p ≠ 0 := orb_avoid p List.mem_cons_self
lemma orb_ne_D (p : Fin 50 × Fin 12) (i : Fin 24) : orb p ≠ Dvec i := orb_avoid p (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩))

lemma ofr_inj : Function.Injective ofr := by
  rintro (_ | p) (_ | p') h
  · rfl
  · exact absurd h.symm (orb_ne_zero p')
  · exact absurd h (orb_ne_zero p)
  · exact congrArg some (orb_inj h)

lemma Dvec_ne_zero : ∀ i, Dvec i ≠ 0 := by decide +kernel
lemma ofr_ne_D (o) (i : Fin 24) : ofr o ≠ Dvec i := by
  cases o with
  | none => exact (Dvec_ne_zero i).symm
  | some p => exact orb_ne_D p i

/-- the opposite frequency -/
def oneg : Option (Fin 50 × Fin 12) → Option (Fin 50 × Fin 12)
  | none => none
  | some p => some (p.1, ⟨(p.2.1 + 6) % 12, by omega⟩)

lemma ofr_neg (o) : ofr (oneg o) = -ofr o := by
  cases o with
  | none => rfl
  | some p => simp only [oneg, ofr, orb]; rw [mulζ_mod, add_comm, Function.iterate_add_apply, mulζ_six]

lemma sum_ofr {F : IV → ℝ} (h : ∀ s, F (mulζ s) = F s) : ∑ o, F (ofr o) = F 0 + 12 * ∑ i, F (rp i) := by
  have h1 : ∀ i : Fin 50, ∑ j : Fin 12, F (orb (i, j)) = 12 * F (rp i) := by
    intro i
    have h2 : ∀ j : Fin 12, F (orb (i, j)) = F (rp i) := fun j => iter_inv h _ _
    rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have h3 : ∑ p : Fin 50 × Fin 12, F (orb p) = 12 * ∑ i, F (rp i) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => h1 i
  rw [Fintype.sum_option]
  exact congrArg₂ (· + ·) rfl h3

/-! ### The symbol at the frequencies -/

/-- `W(v) = wA v + wB v √3` -/
def wP (v : IV) : ℤ := (1 - formA v) * (2 - formA v) + 3 * (-formB v) * (1 - formB v)
def wR (v : IV) : ℤ := (1 - formA v) * (1 - formB v) + (-formB v) * (2 - formA v)
def wA (v : IV) : ℤ := wP v ^ 2 + 3 * wR v ^ 2
def wB (v : IV) : ℤ := 2 * wP v * wR v

lemma Wsym_toC (v : IV) : Wsym (toC v) = wA v + wB v * √3 := by
  have h3 := sqrt3_sq
  have h : (1 - ‖toC v‖ ^ 2) * (Q - ‖toC v‖ ^ 2) = wP v + wR v * √3 := by
    rw [norm_sq_toC, Q]; simp only [wP, wR]; push_cast
    linear_combination (-(formB v : ℝ) * (1 - formB v)) * h3
  rw [Wsym, ← mul_pow, h, wA, wB]; push_cast
  linear_combination ((wR v : ℝ) ^ 2) * h3

lemma rUV : ∀ i, (wA (rp i) : ℚ) * rU i + 3 * wB (rp i) * rV i = 1 ∧ (wA (rp i) : ℚ) * rV i + wB (rp i) * rU i = 0 := by
  decide +kernel

lemma Wsym_rp (i : Fin 50) : (Wsym (toC (rp i)))⁻¹ = rU i + rV i * √3 := by
  obtain ⟨h1, h2⟩ := rUV i
  have h1' : (wA (rp i) : ℝ) * rU i + 3 * wB (rp i) * rV i = 1 := by exact_mod_cast h1
  have h2' : (wA (rp i) : ℝ) * rV i + wB (rp i) * rU i = 0 := by exact_mod_cast h2
  refine inv_eq_of_mul_eq_one_right ?_
  rw [Wsym_toC]
  linear_combination h1' + √3 * h2' + (wB (rp i) : ℝ) * rV i * sqrt3_sq

lemma Wsym_zero : (Wsym (toC 0))⁻¹ = 7 - 4 * √3 := by
  have h3 := sqrt3_sq
  refine inv_eq_of_mul_eq_one_right ?_
  rw [toC_zero, Wsym, norm_zero, Q]
  linear_combination (-9 - 4 * √3) * h3

lemma Wsym_rot (s : IV) : Wsym (toC (mulζ s)) = Wsym (toC s) := by
  rw [toC_mulζ, Wsym, Wsym, norm_mul, norm_ζ, one_mul]

lemma Wsym_ofr_pos (o) : 0 < Wsym (toC (ofr o)) := by
  refine lt_of_le_of_ne (Wsym_nonneg _) fun h => ?_
  have h1 := (Wsym_eq_zero _).1 h.symm
  obtain ⟨i, hi⟩ := rigid_i h1
  exact ofr_ne_D o i (toC_injective hi).symm

/-! ### `e₁(t)` -/

/-- the coefficient of `f'(u)` at the frequency `s ∉ D` -/
noncomputable def gco (t : ℝ) (s : IV) : ℝ := -3 * t ^ 2 * A2 s + 4 * t ^ 3 * A3 s

/-- the coefficients of `e₁` in `ℚ(√3)` -/
noncomputable def e1 (t : ℝ) : ℝ := (51702 - 29544 * √3) * t ^ 4 + (-1905792 + 1089024 * √3) * t ^ 5
  + (15647731879781709281 / 740459312450 - 4470780537080488366 / 370229656225 * √3) * t ^ 6

lemma sums_check : (∑ i, (rA i : ℚ) ^ 2 * rU i, ∑ i, (rA i : ℚ) ^ 2 * rV i, ∑ i, (rA i * rB i : ℚ) * rU i, ∑ i, (rA i * rB i : ℚ) * rV i,
    ∑ i, (rB i : ℚ) ^ 2 * rU i, ∑ i, (rB i : ℚ) ^ 2 * rV i) = ((51702 - 9 / 4 * 24 ^ 2 * 7) / 27, (-29544 + 9 / 4 * 24 ^ 2 * 4) / 27,
      (-1905792 + 6 * 24 * 192 * 7) / (-72), (1089024 - 6 * 24 * 192 * 4) / (-72),
      (15647731879781709281 / 740459312450 - 4 * 192 ^ 2 * 7) / 48, (-4470780537080488366 / 370229656225 + 4 * 192 ^ 2 * 4) / 48) := by
  decide +kernel

theorem e1_eq (t : ℝ) : ∑ o, gco t (ofr o) ^ 2 / (4 * Wsym (toC (ofr o))) = e1 t := by
  have h1 := sum_ofr (F := fun s => gco t s ^ 2 / (4 * Wsym (toC s))) (fun s => by
    simp only [gco, A2_rot, A3_rot, Wsym_rot])
  have h := sums_check
  simp only [Prod.mk.injEq] at h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  have k1 := congrArg (Rat.cast : ℚ → ℝ) g1
  push_cast at k1
  have k2 := congrArg (Rat.cast : ℚ → ℝ) g2
  push_cast at k2
  have k3 := congrArg (Rat.cast : ℚ → ℝ) g3
  push_cast at k3
  have k4 := congrArg (Rat.cast : ℚ → ℝ) g4
  push_cast at k4
  have k5 := congrArg (Rat.cast : ℚ → ℝ) g5
  push_cast at k5
  have k6 := congrArg (Rat.cast : ℚ → ℝ) g6
  push_cast at k6
  have e : ∀ s : IV, gco t s ^ 2 / (4 * Wsym (toC s)) = gco t s ^ 2 / 4 * (Wsym (toC s))⁻¹ := fun s => by
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (Wsym _)]
  have e3 : ∀ i, gco t (rp i) ^ 2 / (4 * Wsym (toC (rp i))) = (-3 * t ^ 2 * (rA i : ℝ) + 4 * t ^ 3 * (rB i : ℝ)) ^ 2 / 4 * ((rU i : ℝ) + rV i * √3) :=
    fun i => by rw [e, Wsym_rp, gco, rA_eq, rB_eq]
  rw [h1, e 0, Wsym_zero, gco, A2_zero, A3_zero, Finset.sum_congr rfl fun i _ => e3 i]
  have e2 : ∑ i, (-3 * t ^ 2 * (rA i : ℝ) + 4 * t ^ 3 * (rB i : ℝ)) ^ 2 / 4 * ((rU i : ℝ) + rV i * √3)
      = 9 / 4 * t ^ 4 * (∑ i, (rA i : ℝ) ^ 2 * rU i + √3 * ∑ i, (rA i : ℝ) ^ 2 * rV i)
        - 6 * t ^ 5 * (∑ i, (rA i * rB i : ℝ) * rU i + √3 * ∑ i, (rA i * rB i : ℝ) * rV i)
        + 4 * t ^ 6 * (∑ i, (rB i : ℝ) ^ 2 * rU i + √3 * ∑ i, (rB i : ℝ) ^ 2 * rV i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2, k1, k2, k3, k4, k5, k6, e1]
  push_cast
  ring

end Dodecagonal
