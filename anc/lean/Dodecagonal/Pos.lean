import Dodecagonal.Conc

/-! # Positivity of the sum of squares for real fields near the two shells -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped SchwartzMap InnerProductSpace ENNReal

section conj
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {f g : smAlg Ω}

lemma cj_cj (f : smAlg Ω) : cj (cj f) = f := Subtype.ext (funext fun ω => Complex.conj_conj _)
lemma cj_add (f g : smAlg Ω) : cj (f + g) = cj f + cj g := Subtype.ext (funext fun ω => map_add _ _ _)
lemma cj_mul (f g : smAlg Ω) : cj (f * g) = cj f * cj g := Subtype.ext (funext fun ω => map_mul _ _ _)
lemma cj_smul (c : ℂ) (f : smAlg Ω) : cj (c • f) = (starRingEnd ℂ) c • cj f := Subtype.ext (funext fun ω => map_mul _ _ _)
lemma cj_one : cj (1 : smAlg Ω) = 1 := Subtype.ext (funext fun ω => map_one _)
lemma cj_prod {I : Type*} (s : Finset I) (f : I → smAlg Ω) : cj (∏ i ∈ s, f i) = ∏ i ∈ s, cj (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cj_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, cj_mul, ih]

lemma cj_dvs (v : ℂ) (f : smAlg Ω) : cj (dvs v f) = dvs v (cj f) := Subtype.ext (funext fun ω => (f.2.dv_conj v ω).symm)
lemma cj_derL (a b : ℂ) (f : smAlg Ω) : cj (derL a b f) = derL ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) (cj f) := by
  rw [derL_dvs, derL_dvs, cj_add, cj_smul, cj_smul, cj_dvs, cj_dvs]
lemma cj_Z (f : smAlg Ω) : cj ((fieldTr P).Z f) = (-1 : ℂ) • (fieldTr P).W (cj f) := by
  change cj (derL (-I) 1 f) = (-1 : ℂ) • derL (-I) (-1) (cj f)
  rw [cj_derL, derL_dvs, derL_dvs]; simp only [map_neg, conj_I, map_one, neg_neg, smul_add, smul_smul]; norm_num
lemma cj_W (f : smAlg Ω) : cj ((fieldTr P).W f) = (-1 : ℂ) • (fieldTr P).Z (cj f) := by
  change cj (derL (-I) (-1) f) = (-1 : ℂ) • derL (-I) 1 (cj f)
  rw [cj_derL, derL_dvs, derL_dvs]; simp only [map_neg, conj_I, map_one, neg_neg, smul_add, smul_smul]; norm_num
lemma cj_op (F : Polynomial ℝ) (f : smAlg Ω) : cj ((fieldTr P).op F f) = (fieldTr P).op F (cj f) := by
  induction F using Polynomial.induction_on' generalizing f with
  | add p q hp hq => rw [DiffTr.op_add, DiffTr.op_add, cj_add, hp, hq]
  | monomial n c =>
    induction n generalizing f with
    | zero => rw [Polynomial.monomial_zero_left, DiffTr.op_C, DiffTr.op_C, cj_smul, conj_ofReal]
    | succ n ih =>
      rw [← Polynomial.monomial_mul_X, DiffTr.op_mul, DiffTr.op_mul, DiffTr.op_X, DiffTr.op_X, ih, cj_Z (P := P), cj_W (P := P), Derivation.map_smul, map_smul, map_smul, smul_smul, (fieldTr P).comm]
      norm_num

open MvPolynomial in
/-- conjugation of symbols -/
noncomputable def sg {I : Type*} : MvPolynomial (I × Bool) ℂ →+* MvPolynomial (I × Bool) ℂ :=
  eval₂Hom (C.comp (starRingEnd ℂ)) fun p => -X (p.1, !p.2)

open MvPolynomial in
lemma cj_act {I : Type*} [Fintype I] [DecidableEq I] (m : MvPolynomial (I × Bool) ℂ) (f : I → smAlg Ω) :
    cj ((fieldTr P).act f m) = (fieldTr P).act (fun i => cj (f i)) (sg m) := by
  induction m using MvPolynomial.induction_on generalizing f with
  | C c =>
    have h1 : ∀ (c : ℂ) (f : I → smAlg Ω), (fieldTr P).act f (C c) = c • ∏ i, f i := by
      intro c f
      rw [← DiffTr.act_one, ← map_smul, MvPolynomial.smul_eq_C_mul, mul_one]
    rw [h1, cj_smul, cj_prod, sg, coe_eval₂Hom, eval₂_C, RingHom.comp_apply, h1]
  | add p q hp hq => rw [map_add, cj_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    obtain ⟨i, e⟩ := i
    have h2 : ∀ (f : I → smAlg Ω) (u : smAlg Ω) (q : MvPolynomial (I × Bool) ℂ), (fieldTr P).act (Function.update f i ((-1 : ℂ) • u)) q = (-1 : ℂ) • (fieldTr P).act (Function.update f i u) q := by
      intro f u q
      induction q using MvPolynomial.induction_on' with
      | monomial s c =>
        rw [DiffTr.act_monomial, DiffTr.act_monomial, smul_comm (-1 : ℂ) c]
        congr 1
        simp only [DiffTr.mon]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, Function.update_self, DiffTr.jet, DiffTr.jet, ← smul_mul_assoc]
        congr 1
        · have h3 : ∀ (D : Derivation ℂ (smAlg Ω) (smAlg Ω)) (n : ℕ) (x : smAlg Ω), D^[n] ((-1 : ℂ) • x) = (-1 : ℂ) • D^[n] x := by
            intro D n
            induction n with
            | zero => intro x; rfl
            | succ n ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, D.map_smul, ih]
          rw [h3, h3]
        · refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      | add p q hp hq => rw [map_add, map_add, hp, hq, smul_add]
    have h4 : (fun j => cj (Function.update f i ((fieldTr P).Z (f i)) j)) = Function.update (fun j => cj (f j)) i ((-1 : ℂ) • (fieldTr P).W (cj (f i))) := by
      funext j; by_cases h : j = i
      · subst h; rw [Function.update_self, Function.update_self, cj_Z]
      · rw [Function.update_of_ne h, Function.update_of_ne h]
    have h5 : (fun j => cj (Function.update f i ((fieldTr P).W (f i)) j)) = Function.update (fun j => cj (f j)) i ((-1 : ℂ) • (fieldTr P).Z (cj (f i))) := by
      funext j; by_cases h : j = i
      · subst h; rw [Function.update_self, Function.update_self, cj_W]
      · rw [Function.update_of_ne h, Function.update_of_ne h]
    have h6 : sg (p * X (i, e)) = (-1 : ℂ) • (X (i, !e) * sg p) := by
      rw [map_mul, neg_smul, one_smul, mul_comm (X _)]
      conv_lhs => rw [show sg (X (i, e)) = -X (i, !e) from by rw [sg, coe_eval₂Hom, eval₂_X]]
      ring
    rw [h6, map_smul, mul_comm p]
    cases e
    · rw [DiffTr.act_Z, hp, h4, h2, Bool.not_false, DiffTr.act_W]
    · rw [DiffTr.act_W, hp, h5, h2, Bool.not_true, DiffTr.act_Z]

lemma sg_X (p : Fin 2 × Bool) : sg (MvPolynomial.X p) = -MvPolynomial.X (R := ℂ) (p.1, !p.2) := by
  rw [sg, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
lemma sg_alg (c : ℝ) : sg (algebraMap ℝ (MvPolynomial (Fin 2 × Bool) ℂ) c) = algebraMap ℝ _ c := by
  change sg (MvPolynomial.C (c : ℂ)) = MvPolynomial.C (c : ℂ)
  rw [sg, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply, conj_ofReal]
lemma even_neg {R : Type*} [CommRing R] (h x y : R) (m : ℕ) : (h * (-x - -y)) ^ (2 * m) = (h * (x - y)) ^ (2 * m) := by
  rw [show h * (-x - -y) = -(h * (x - y)) by ring, Even.neg_pow (even_two_mul m)]
lemma sg_zp (s : ℝ) (e : Bool) (m : ℕ) : sg (DiffTr.zp s e m) = DiffTr.zp s (!e) m := by
  rw [DiffTr.zp, map_mul sg, sg_alg, map_pow sg, map_mul sg, map_sub sg, sg_alg, sg_X, sg_X, even_neg]
  rfl
lemma cj_pair (x y : smAlg Ω) : (fun i => cj ((![x, y] : Fin 2 → smAlg Ω) i)) = ![cj x, cj y] := by funext i; fin_cases i <;> rfl
lemma cj_zm (s : ℝ) (e : Bool) (m : ℕ) (x y : smAlg Ω) : cj ((fieldTr P).zm s e m x y) = (fieldTr P).zm s (!e) m (cj x) (cj y) := by
  rw [DiffTr.zm, cj_act, cj_pair, sg_zp]
  rfl
lemma cj_jj (x y : smAlg Ω) : cj ((fieldTr P).jj x y) = (-1 : ℂ) • (fieldTr P).jj (cj x) (cj y) := by
  rw [DiffTr.jj, cj_act, DiffTr.jj]
  have e1 : (fun i => cj ((![x, y] : Fin 2 → smAlg Ω) i)) = ![cj x, cj y] := by funext i; fin_cases i <;> rfl
  have hx : ∀ p : Fin 2 × Bool, sg (MvPolynomial.X p) = -MvPolynomial.X (R := ℂ) (p.1, !p.2) := fun p => by
    rw [sg, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  have h2 : sg DiffTr.jp = (-1 : ℂ) • DiffTr.jp := by
    simp only [DiffTr.jp, map_mul, map_sub, hx, neg_smul, one_smul, Bool.not_true, Bool.not_false]
    ring
  rw [e1, h2, map_smul]
lemma jj_eq {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A) (x y : A) : δ.jj x y = δ.W x * δ.Z y - δ.Z x * δ.W y := by
  rw [DiffTr.jj, DiffTr.jp, map_sub, DiffTr.act_W, DiffTr.act_Z]
  have h : ∀ (u : A) (e : Bool), (MvPolynomial.X (1, e) : MvPolynomial (Fin 2 × Bool) ℂ) = MvPolynomial.X (1, e) * 1 := fun _ _ => (mul_one _).symm
  rw [h 1 false, h 1 true, DiffTr.act_Z, DiffTr.act_W, DiffTr.act_one, DiffTr.act_one, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [Function.update]

/-! ### The bilinear form in terms of multipliers -/

lemma tr_one : (fieldTr P).tr 1 = 1 := by
  change ∫ _, (1 : ℂ) ∂P = 1
  simp
/-- the radial multiplier -/
noncomputable def rm (F : Polynomial ℝ) (k : ℂ) : ℝ := F.eval (‖k‖ ^ 2)
lemma bl_inner (F : Polynomial ℝ) (hf : cj f = f) (g : smAlg Ω) : (fieldTr P).bl F f g = ⟪cl P f, (R2 P).rs (cl P g) (rm F)⟫_ℂ := by
  rw [DiffTr.bl_symm, DiffTr.bl, mul_comm]
  change _ = ⟪cl P f, (R2 P).sp (cl P g) fun k => ((F.eval (‖k‖ ^ 2) : ℝ) : ℂ)⟫_ℂ
  rw [← (op_sp (P := P) F g).2, inner_cl, hf]; rfl
lemma tr_inner (f : smAlg Ω) : (fieldTr P).tr f = ⟪cl P 1, cl P f⟫_ℂ := by rw [inner_cl, cj_one, one_mul]; rfl
lemma op_one' {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A) (F : Polynomial ℝ) : δ.op F 1 = ((F.eval 0 : ℝ) : ℂ) • (1 : A) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [δ.op_add, hp, hq, Polynomial.eval_add, ofReal_add, add_smul]
  | monomial n c =>
    cases n with
    | zero => rw [Polynomial.monomial_zero_left, δ.op_C, Polynomial.eval_C]
    | succ n => rw [← Polynomial.monomial_mul_X, δ.op_mul, δ.op_X]; simp
lemma bl_sq {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A) (c : Polynomial ℝ) (x y : A) : δ.bl (c ^ 2) x y = δ.tr (δ.op c x * δ.op c y) := by
  rw [DiffTr.bl, sq, δ.op_mul]
  change δ.bl c (δ.op c x) y = _
  rw [δ.bl_symm, DiffTr.bl, mul_comm]
end conj
end Dodecagonal
