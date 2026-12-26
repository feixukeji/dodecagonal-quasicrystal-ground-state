import Dodecagonal.IdealEst
import Dodecagonal.CertMk

/-! # Functionals of two fields that vanish on the circles -/

universe u

namespace Dodecagonal
open MvPolynomial Cir

/-- functionals of two elements of a differential algebra with trace -/
abbrev Fnl := ∀ (A : Type u) [CommRing A] [Algebra ℂ A], DiffTr A → A → A → ℂ

noncomputable def rsq (t : Bool) : ℝ := cond t rr 1

/-- linear combinations of forms whose symbols vanish on the circles -/
inductive Nul : Fnl.{u} → Prop
  | form {n : ℕ} (ty : Fin n → Bool) {m : MvPolynomial (Fin n × Bool) ℂ} (hm : m ∈ cirIdeal (fun i => rsq (ty i))) (hn : 2 ≤ n) :
      Nul (fun _ _ _ δ a b => δ.tr (δ.act (fun i => cond (ty i) b a) m))
  | add {Φ Ψ : Fnl.{u}} : Nul Φ → Nul Ψ → Nul (fun A _ _ δ a b => Φ A δ a b + Ψ A δ a b)
  | smul (c : ℂ) {Φ : Fnl.{u}} : Nul Φ → Nul (fun A _ _ δ a b => c * Φ A δ a b)

/-- the same with a fixed number `n` of factors -/
inductive NulN (n : ℕ) : Fnl.{u} → Prop
  | form (ty : Fin n → Bool) {m : MvPolynomial (Fin n × Bool) ℂ} (hm : m ∈ cirIdeal (fun i => rsq (ty i))) :
      NulN n (fun _ _ _ δ a b => δ.tr (δ.act (fun i => cond (ty i) b a) m))
  | add {Φ Ψ : Fnl.{u}} : NulN n Φ → NulN n Ψ → NulN n (fun A _ _ δ a b => Φ A δ a b + Ψ A δ a b)
  | smul (c : ℂ) {Φ : Fnl.{u}} : NulN n Φ → NulN n (fun A _ _ δ a b => c * Φ A δ a b)
lemma NulN.nul {n : ℕ} (hn : 2 ≤ n) {Φ : Fnl.{u}} (h : NulN n Φ) : Nul Φ := by
  induction h with
  | form ty hm => exact .form ty hm hn
  | add _ _ h1 h2 => exact h1.add h2
  | smul c _ h => exact h.smul c
lemma NulN.congr {n : ℕ} {Φ Ψ : Fnl.{u}} (h : NulN n Φ) (e : ∀ (A : Type u) [CommRing A] [Algebra ℂ A] (δ : DiffTr A) (a b : A), Ψ A δ a b = Φ A δ a b) : NulN n Ψ := by
  have : Ψ = Φ := by funext A _ _ δ a b; exact e A δ a b
  rwa [this]

lemma Nul.congr {Φ Ψ : Fnl.{u}} (h : Nul Φ) (e : ∀ (A : Type u) [CommRing A] [Algebra ℂ A] (δ : DiffTr A) (a b : A), Ψ A δ a b = Φ A δ a b) : Nul Ψ := by
  have : Ψ = Φ := by funext A _ _ δ a b; exact e A δ a b
  rwa [this]

namespace DiffTr
variable {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A)

/-! ### The bilinear form of a multiplier -/

/-- `E[(F(-Δ) x) y]` -/
noncomputable def bl (F : Polynomial ℝ) (x y : A) : ℂ := δ.tr (δ.op F x * y)

lemma tr_lap_symm (x y : A) : δ.tr (δ.Z (δ.W x) * y) = δ.tr (δ.Z (δ.W y) * x) := by
  have h1 := δ.tr_Z (δ.W x * y)
  have h2 := δ.tr_W (x * δ.Z y)
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul] at h1 h2
  rw [mul_comm (δ.Z (δ.W x)), mul_comm (δ.Z (δ.W y)), δ.comm y]
  rw [mul_comm (δ.Z y) (δ.W x)] at h2
  linear_combination h1 - h2
lemma bl_symm (F : Polynomial ℝ) (x y : A) : δ.bl F x y = δ.bl F y x := by
  unfold bl
  induction F using Polynomial.induction_on' generalizing x y with
  | add p q hp hq => rw [δ.op_add, δ.op_add, add_mul, add_mul, map_add, map_add, hp, hq]
  | monomial n c =>
    induction n generalizing x y with
    | zero => rw [Polynomial.monomial_zero_left, δ.op_C, δ.op_C, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, mul_comm]
    | succ n ih =>
      have e : (Polynomial.monomial (n + 1) c : Polynomial ℝ) = Polynomial.monomial n c * Polynomial.X := by rw [Polynomial.monomial_mul_X]
      have e' : (Polynomial.monomial (n + 1) c : Polynomial ℝ) = Polynomial.X * Polynomial.monomial n c := by rw [Polynomial.X_mul_monomial]
      conv_lhs => rw [e, δ.op_mul, δ.op_X, ih]
      conv_rhs => rw [e', δ.op_mul, δ.op_X, tr_lap_symm]
      rw [mul_comm]

lemma bl_add_left (F : Polynomial ℝ) (x x' y : A) : δ.bl F (x + x') y = δ.bl F x y + δ.bl F x' y := by
  simp only [bl, map_add, add_mul]
lemma bl_smul_left (F : Polynomial ℝ) (c : ℂ) (x y : A) : δ.bl F (c • x) y = c * δ.bl F x y := by
  simp only [bl, map_smul, smul_mul_assoc, smul_eq_mul]
lemma bl_add_right (F : Polynomial ℝ) (x y y' : A) : δ.bl F x (y + y') = δ.bl F x y + δ.bl F x y' := by
  simp only [bl, map_add, mul_add]
lemma bl_smul_right (F : Polynomial ℝ) (c : ℂ) (x y : A) : δ.bl F x (c • y) = c * δ.bl F x y := by
  simp only [bl, map_smul, mul_smul_comm, smul_eq_mul]
lemma bl_add (F G : Polynomial ℝ) (x y : A) : δ.bl (F + G) x y = δ.bl F x y + δ.bl G x y := by
  simp only [bl, δ.op_add, map_add, add_mul]
lemma bl_C (c : ℝ) (F : Polynomial ℝ) (x y : A) : δ.bl (Polynomial.C c * F) x y = c * δ.bl F x y := by
  simp only [bl, δ.op_mul, δ.op_C, smul_mul_assoc, map_smul, smul_eq_mul]
lemma bl_sub (F G : Polynomial ℝ) (x y : A) : δ.bl (F - G) x y = δ.bl F x y - δ.bl G x y := by
  have h : F - G = F + Polynomial.C (-1) * G := by rw [Polynomial.C_neg, Polynomial.C_1]; ring
  rw [h, bl_add, bl_C]; push_cast; ring

/-! ### Symbols of products of pairs -/

lemma pf {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] (σ : I ⊕ J ≃ K) (f : K → A) (F : Polynomial ℝ)
    (m : MvPolynomial (I × Bool) ℂ) (m' : MvPolynomial (J × Bool) ℂ) :
    δ.op F (δ.act (fun i => f (σ (Sum.inl i))) m) * δ.act (fun j => f (σ (Sum.inr j))) m'
      = δ.act f (Polynomial.aeval ((∑ i, X (σ (Sum.inl i), false)) * ∑ i, X (σ (Sum.inl i), true)) F
          * rename (Prod.map (σ ∘ Sum.inl) id) m * rename (Prod.map (σ ∘ Sum.inr) id) m') := by
  rw [← δ.act_op, ← δ.act_mul]
  have e : Sum.elim (fun i => f (σ (Sum.inl i))) (fun j => f (σ (Sum.inr j))) = f ∘ σ := by
    funext x; rcases x with x | x <;> rfl
  rw [e, ← δ.act_perm]
  congr 1
  rw [map_mul, rename_rename, rename_rename, map_mul]
  have e1 : (Prod.map σ id ∘ il : I × Bool → K × Bool) = Prod.map (σ ∘ Sum.inl) id := rfl
  have e2 : (Prod.map σ id ∘ ir : J × Bool → K × Bool) = Prod.map (σ ∘ Sum.inr) id := rfl
  rw [e1, e2]
  congr 2
  have h := Polynomial.aeval_algHom_apply ((rename (R := ℂ) (Prod.map (σ ∘ Sum.inl) id : I × Bool → K × Bool)).restrictScalars ℝ) ((∑ i, X (i, false)) * ∑ i, X (i, true)) F
  rw [AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply] at h
  rw [← h, map_mul, map_sum, map_sum]
  simp only [rename_X]; rfl

/-- renaming a pair -/
noncomputable def pr {n : ℕ} (i j : Fin n) : MvPolynomial (Fin 2 × Bool) ℂ →ₐ[ℂ] MvPolynomial (Fin n × Bool) ℂ := rename (Prod.map ![i, j] id)
/-- the squared length of a sum of two -/
noncomputable def tt {n : ℕ} (i j : Fin n) : MvPolynomial (Fin n × Bool) ℂ := (X (i, false) + X (j, false)) * (X (i, true) + X (j, true))

lemma pf4 {i j k l : Fin 4} (h : Function.Bijective (Sum.elim ![i, j] ![k, l] : Fin 2 ⊕ Fin 2 → Fin 4)) (f : Fin 4 → A) (F : Polynomial ℝ) (m m' : MvPolynomial (Fin 2 × Bool) ℂ) :
    δ.bl F (δ.act ![f i, f j] m) (δ.act ![f k, f l] m') = δ.tr (δ.act f (Polynomial.aeval (tt i j) F * pr i j m * pr k l m')) := by
  have := δ.pf (Equiv.ofBijective _ h) f F m m'
  have e1 : (fun x => f ((Equiv.ofBijective _ h) (Sum.inl x))) = ![f i, f j] := by funext x; fin_cases x <;> rfl
  have e2 : (fun x => f ((Equiv.ofBijective _ h) (Sum.inr x))) = ![f k, f l] := by funext x; fin_cases x <;> rfl
  rw [e1, e2] at this
  rw [bl, this]
  simp only [Fin.sum_univ_two]
  rfl

lemma act_pair (x y : A) : δ.act ![x, y] 1 = x * y := by rw [δ.act_one, Fin.prod_univ_two]; rfl
lemma act_uno (x : A) : δ.act ![x] 1 = x := by rw [δ.act_one, Fin.prod_univ_one]; rfl

lemma pf3 (f : Fin 3 → A) (F : Polynomial ℝ) : δ.bl F (f 0) (f 1 * f 2) = δ.tr (δ.act f (Polynomial.aeval (X (0, false) * X (0, true)) F)) := by
  have h : Function.Bijective (Sum.elim ![0] ![1, 2] : Fin 1 ⊕ Fin 2 → Fin 3) := by decide
  have := δ.pf (Equiv.ofBijective _ h) f F 1 1
  have e1 : (fun x => f ((Equiv.ofBijective _ h) (Sum.inl x))) = ![f 0] := by funext x; fin_cases x; rfl
  have e2 : (fun x => f ((Equiv.ofBijective _ h) (Sum.inr x))) = ![f 1, f 2] := by funext x; fin_cases x <;> rfl
  rw [e1, e2, act_pair, act_uno, map_one, map_one, mul_one, mul_one] at this
  rw [bl, this]
  simp only [Fin.sum_univ_one]
  rfl
lemma pf2 (f : Fin 2 → A) (F : Polynomial ℝ) : δ.bl F (f 0) (f 1) = δ.tr (δ.act f (Polynomial.aeval (X (0, false) * X (0, true)) F)) := by
  have h : Function.Bijective (Sum.elim ![0] ![1] : Fin 1 ⊕ Fin 1 → Fin 2) := by decide
  have := δ.pf (Equiv.ofBijective _ h) f F 1 1
  have e1 : (fun x => f ((Equiv.ofBijective _ h) (Sum.inl x))) = ![f 0] := by funext x; fin_cases x; rfl
  have e2 : (fun x => f ((Equiv.ofBijective _ h) (Sum.inr x))) = ![f 1] := by funext x; fin_cases x; rfl
  rw [e1, e2, act_uno, act_uno, map_one, map_one, mul_one, mul_one] at this
  rw [bl, this]
  simp only [Fin.sum_univ_one]
  rfl
end DiffTr

/-! ### The quotient ring -/

section quot
variable {n : ℕ} (ty : Fin n → Bool)

/-- the ring of functions on the zero-sum configurations -/
abbrev Qt : Type := MvPolynomial (Fin n × Bool) ℂ ⧸ cirIdeal (fun i => rsq (ty i))
noncomputable def qm : MvPolynomial (Fin n × Bool) ℂ →ₐ[ℝ] Qt ty := Ideal.Quotient.mkₐ ℝ _
noncomputable def qz (i : Fin n) : Qt ty := qm ty (X (i, false))
noncomputable def qw (i : Fin n) : Qt ty := qm ty (X (i, true))
lemma qm_zero {m : MvPolynomial (Fin n × Bool) ℂ} : qm ty m = 0 ↔ m ∈ cirIdeal (fun i => rsq (ty i)) := Ideal.Quotient.eq_zero_iff_mem
lemma qzw (i : Fin n) : qz ty i * qw ty i = algebraMap ℝ (Qt ty) (rsq (ty i)) := by
  have h : X (i, false) * X (i, true) - C (rsq (ty i) : ℂ) ∈ cirIdeal (fun i => rsq (ty i)) :=
    Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have h2 := (qm_zero ty).2 h
  rw [map_sub, map_mul, sub_eq_zero] at h2
  exact h2.trans ((qm ty).commutes _)
lemma qz_sum : ∑ i, qz ty i = 0 := by
  have h : ∑ i, X (i, false) ∈ cirIdeal (fun i => rsq (ty i)) := Submodule.mem_sup_right (Submodule.mem_sup_left (Ideal.subset_span rfl))
  have h2 := (qm_zero ty).2 h
  rwa [map_sum] at h2
lemma qw_sum : ∑ i, qw ty i = 0 := by
  have h : ∑ i, X (i, true) ∈ cirIdeal (fun i => rsq (ty i)) := Submodule.mem_sup_right (Submodule.mem_sup_right (Ideal.subset_span rfl))
  have h2 := (qm_zero ty).2 h
  rwa [map_sum] at h2
lemma qm_aeval (x : MvPolynomial (Fin n × Bool) ℂ) (F : Polynomial ℝ) : qm ty (Polynomial.aeval x F) = Polynomial.aeval (qm ty x) F :=
  (Polynomial.aeval_algHom_apply _ _ _).symm
lemma qm_tt (i j : Fin n) : qm ty (DiffTr.tt i j) = (qz ty i + qz ty j) * (qw ty i + qw ty j) := by
  rw [DiffTr.tt, map_mul, map_add, map_add]; rfl
end quot

end Dodecagonal
