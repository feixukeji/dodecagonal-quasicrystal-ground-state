import Mathlib

/-! # Multilinear forms with polynomial symbols

An algebra with two commuting derivations `Z = -i(∂₁ + i∂₂)`, `W = -i(∂₁ - i∂₂)` and a trace that vanishes on derivatives.
A polynomial in the variables `(i, false)`, `(i, true)` acts on the tuple `f` with `Z`, `W` on the factor number `i`. -/

namespace Dodecagonal
open MvPolynomial Finset

/-- commuting derivations and an invariant trace -/
structure DiffTr (A : Type*) [CommRing A] [Algebra ℂ A] where
  Z : Derivation ℂ A A
  W : Derivation ℂ A A
  comm : ∀ a, Z (W a) = W (Z a)
  tr : A →ₗ[ℂ] ℂ
  tr_Z : ∀ a, tr (Z a) = 0
  tr_W : ∀ a, tr (W a) = 0

namespace DiffTr
variable {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A)

/-- `Z^j W^k a` -/
def jet (j k : ℕ) (a : A) : A := δ.Z^[j] (δ.W^[k] a)

lemma Z_iter_W (k : ℕ) (a : A) : δ.Z (δ.W^[k] a) = δ.W^[k] (δ.Z a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, δ.comm, Function.iterate_succ_apply]

lemma jet_Z (j k : ℕ) (a : A) : δ.jet j k (δ.Z a) = δ.jet (j + 1) k a := by
  rw [jet, jet, ← Z_iter_W, Function.iterate_succ_apply]
lemma jet_W (j k : ℕ) (a : A) : δ.jet j k (δ.W a) = δ.jet j (k + 1) a := by
  rw [jet, jet, Function.iterate_succ_apply]
lemma Z_jet (j k : ℕ) (a : A) : δ.Z (δ.jet j k a) = δ.jet (j + 1) k a := by
  rw [jet, jet, Function.iterate_succ_apply']
lemma W_iter_Z (j : ℕ) (a : A) : δ.W (δ.Z^[j] a) = δ.Z^[j] (δ.W a) := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih, ← δ.comm, Function.iterate_succ_apply]
lemma W_jet (j k : ℕ) (a : A) : δ.W (δ.jet j k a) = δ.jet j (k + 1) a := by
  rw [jet, jet, W_iter_Z, Function.iterate_succ_apply']
lemma jet_zero (a : A) : δ.jet 0 0 a = a := rfl

section forms
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- the action of a monomial -/
def mon (f : I → A) (s : I × Bool →₀ ℕ) : A := ∏ i, δ.jet (s (i, false)) (s (i, true)) (f i)

/-- the action of a polynomial -/
noncomputable def act (f : I → A) : MvPolynomial (I × Bool) ℂ →ₗ[ℂ] A := (basisMonomials (I × Bool) ℂ).constr ℂ (δ.mon f)

lemma act_monomial (f : I → A) (s : I × Bool →₀ ℕ) (c : ℂ) : δ.act f (monomial s c) = c • δ.mon f s := by
  have h : monomial s c = c • basisMonomials (I × Bool) ℂ s := by rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, act, Module.Basis.constr_basis]

lemma act_one (f : I → A) : δ.act f 1 = ∏ i, f i := by
  rw [← C_1, C_apply, act_monomial, one_smul]; rfl

lemma mon_Z (f : I → A) (i : I) (s : I × Bool →₀ ℕ) : δ.mon f (Finsupp.single (i, false) 1 + s) = δ.mon (Function.update f i (δ.Z (f i))) s := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp [jet_Z, add_comm]
  · simp [Function.update_of_ne h, Finsupp.single_apply, Ne.symm h]

lemma mon_W (f : I → A) (i : I) (s : I × Bool →₀ ℕ) : δ.mon f (Finsupp.single (i, true) 1 + s) = δ.mon (Function.update f i (δ.W (f i))) s := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp [jet_W, add_comm]
  · simp [Function.update_of_ne h, Finsupp.single_apply, Ne.symm h]

lemma act_Z (f : I → A) (i : I) (m : MvPolynomial (I × Bool) ℂ) :
    δ.act f (X (i, false) * m) = δ.act (Function.update f i (δ.Z (f i))) m := by
  induction m using MvPolynomial.induction_on' with
  | monomial s c => rw [X, monomial_mul, one_mul, act_monomial, act_monomial, mon_Z]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]

lemma act_W (f : I → A) (i : I) (m : MvPolynomial (I × Bool) ℂ) :
    δ.act f (X (i, true) * m) = δ.act (Function.update f i (δ.W (f i))) m := by
  induction m using MvPolynomial.induction_on' with
  | monomial s c => rw [X, monomial_mul, one_mul, act_monomial, act_monomial, mon_W]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]

lemma der_prod (D : Derivation ℂ A A) (g : I → A) (s : Finset I) :
    D (∏ i ∈ s, g i) = ∑ i ∈ s, ∏ j ∈ s, Function.update g i (D (g i)) j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, Finset.sum_insert ha, Finset.prod_insert ha, smul_eq_mul, smul_eq_mul, Function.update_self]
    have h1 : ∏ j ∈ s, Function.update g a (D (g a)) j = ∏ j ∈ s, g j :=
      Finset.prod_congr rfl fun j hj => Function.update_of_ne (by rintro rfl; exact ha hj) _ _
    have h2 : ∀ i ∈ s, ∏ j ∈ insert a s, Function.update g i (D (g i)) j = g a * ∏ j ∈ s, Function.update g i (D (g i)) j := by
      intro i hi
      rw [Finset.prod_insert ha, Function.update_of_ne (by rintro rfl; exact ha hi)]
    rw [h1, Finset.sum_congr rfl h2, ← Finset.mul_sum]; ring

lemma Z_mon (f : I → A) (s : I × Bool →₀ ℕ) : δ.Z (δ.mon f s) = ∑ i, δ.mon f (Finsupp.single (i, false) 1 + s) := by
  rw [mon, der_prod]
  refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp [Z_jet, add_comm]
  · simp [Function.update_of_ne h, Finsupp.single_apply, Ne.symm h]

lemma W_mon (f : I → A) (s : I × Bool →₀ ℕ) : δ.W (δ.mon f s) = ∑ i, δ.mon f (Finsupp.single (i, true) 1 + s) := by
  rw [mon, der_prod]
  refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp [W_jet, add_comm]
  · simp [Function.update_of_ne h, Finsupp.single_apply, Ne.symm h]

/-- the total frequency acts on the product -/
lemma act_sumZ (f : I → A) (m : MvPolynomial (I × Bool) ℂ) : δ.act f ((∑ i, X (i, false)) * m) = δ.Z (δ.act f m) := by
  induction m using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [act_monomial, δ.Z.map_smul, Z_mon, Finset.sum_mul, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [X, monomial_mul, one_mul, act_monomial]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, map_add]

lemma act_sumW (f : I → A) (m : MvPolynomial (I × Bool) ℂ) : δ.act f ((∑ i, X (i, true)) * m) = δ.W (δ.act f m) := by
  induction m using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [act_monomial, δ.W.map_smul, W_mon, Finset.sum_mul, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [X, monomial_mul, one_mul, act_monomial]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, map_add]

/-- the operator `-Δ` -/
def lap : Module.End ℂ A := (δ.Z : A →ₗ[ℂ] A) ∘ₗ (δ.W : A →ₗ[ℂ] A)
lemma lap_apply (a : A) : δ.lap a = δ.Z (δ.W a) := rfl

/-- a function of `-Δ` -/
noncomputable def op (F : Polynomial ℝ) : Module.End ℂ A := Polynomial.aeval δ.lap (F.map (algebraMap ℝ ℂ))

lemma op_mul (F G : Polynomial ℝ) (a : A) : δ.op (F * G) a = δ.op F (δ.op G a) := by
  rw [op, Polynomial.map_mul, map_mul]; rfl
lemma op_add (F G : Polynomial ℝ) (a : A) : δ.op (F + G) a = δ.op F a + δ.op G a := by
  rw [op, Polynomial.map_add, map_add]; rfl
lemma op_C (c : ℝ) (a : A) : δ.op (Polynomial.C c) a = (c : ℂ) • a := by
  rw [op, Polynomial.map_C, Polynomial.aeval_C, Module.algebraMap_end_apply]; rfl
lemma op_X (a : A) : δ.op Polynomial.X a = δ.Z (δ.W a) := by
  rw [op, Polynomial.map_X, Polynomial.aeval_X]; rfl

/-- a function of the total frequency -/
lemma act_op (f : I → A) (F : Polynomial ℝ) (m : MvPolynomial (I × Bool) ℂ) :
    δ.act f (Polynomial.aeval ((∑ i, X (i, false)) * ∑ i, X (i, true)) F * m) = δ.op F (δ.act f m) := by
  induction F using Polynomial.induction_on generalizing m with
  | C c =>
    rw [Polynomial.aeval_C, op_C, IsScalarTower.algebraMap_apply ℝ ℂ, ← Algebra.smul_def, map_smul]; rfl
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, op_add]
  | monomial n c h =>
    have e : (Polynomial.C c * Polynomial.X ^ (n + 1) : Polynomial ℝ) = Polynomial.C c * Polynomial.X ^ n * Polynomial.X := by ring
    rw [e, _root_.map_mul (Polynomial.aeval _), Polynomial.aeval_X, op_mul, op_X, mul_assoc, h, mul_assoc, act_sumZ, act_sumW]

end forms

/-! ### Products, permutations, conjugation -/

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- the inclusions of the variables -/
def il (p : I × Bool) : (I ⊕ J) × Bool := (Sum.inl p.1, p.2)
def ir (p : J × Bool) : (I ⊕ J) × Bool := (Sum.inr p.1, p.2)
lemma il_inj : Function.Injective (il : I × Bool → (I ⊕ J) × Bool) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [il, Prod.mk.injEq, Sum.inl.injEq] at h; exact Prod.ext h.1 h.2
lemma ir_inj : Function.Injective (ir : J × Bool → (I ⊕ J) × Bool) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [ir, Prod.mk.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2

lemma mon_sum (f : I → A) (g : J → A) (s : I × Bool →₀ ℕ) (u : J × Bool →₀ ℕ) :
    δ.mon (Sum.elim f g) (s.mapDomain il + u.mapDomain ir) = δ.mon f s * δ.mon g u := by
  have h1 : ∀ (j : J) (b : Bool), s.mapDomain (il : I × Bool → (I ⊕ J) × Bool) (Sum.inr j, b) = 0 := fun j b =>
    Finsupp.mapDomain_notin_range _ _ (by rintro ⟨⟨a, c⟩, h⟩; simp [il] at h)
  have h2 : ∀ (i : I) (b : Bool), u.mapDomain (ir : J × Bool → (I ⊕ J) × Bool) (Sum.inl i, b) = 0 := fun j b =>
    Finsupp.mapDomain_notin_range _ _ (by rintro ⟨⟨a, c⟩, h⟩; simp [ir] at h)
  have h3 : ∀ (i : I) (b : Bool), s.mapDomain (il : I × Bool → (I ⊕ J) × Bool) (Sum.inl i, b) = s (i, b) := fun i b =>
    Finsupp.mapDomain_apply_of_injective il_inj s (i, b)
  have h4 : ∀ (j : J) (b : Bool), u.mapDomain (ir : J × Bool → (I ⊕ J) × Bool) (Sum.inr j, b) = u (j, b) := fun i b =>
    Finsupp.mapDomain_apply_of_injective ir_inj u (i, b)
  rw [mon, Fintype.prod_sum_type]
  simp only [Finsupp.add_apply, h1, h2, h3, h4, add_zero, zero_add, Sum.elim_inl, Sum.elim_inr]; rfl

/-- the product of two forms -/
lemma act_mul (f : I → A) (g : J → A) (m : MvPolynomial (I × Bool) ℂ) (m' : MvPolynomial (J × Bool) ℂ) :
    δ.act (Sum.elim f g) (rename il m * rename ir m') = δ.act f m * δ.act g m' := by
  induction m using MvPolynomial.induction_on' with
  | monomial s c =>
    induction m' using MvPolynomial.induction_on' with
    | monomial u d =>
      rw [rename_monomial, rename_monomial, monomial_mul, act_monomial, mon_sum, act_monomial, act_monomial, smul_mul_smul_comm]
    | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, map_add, mul_add]
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, map_add, add_mul]

/-- renumbering the factors -/
lemma act_perm (f : J → A) (σ : I ≃ J) (m : MvPolynomial (I × Bool) ℂ) :
    δ.act f (rename (Prod.map σ id) m) = δ.act (f ∘ σ) m := by
  induction m using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [rename_monomial, act_monomial, act_monomial, mon, mon, ← σ.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h : ∀ b, s.mapDomain (Prod.map σ id) (σ i, b) = s (i, b) := fun b =>
      Finsupp.mapDomain_apply_of_injective (σ.injective.prodMap Function.injective_id) s (i, b)
    rw [h, h]; rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]

end DiffTr
end Dodecagonal
