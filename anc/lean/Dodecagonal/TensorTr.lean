import Dodecagonal.LpEst
import Dodecagonal.Ident

/-! # The bilinear trace `x ⊗ y ↦ 𝔼[(κ * x) y]` on `A ⊗ A`

It is invariant under the total derivative, so that the algebra of `Forms` applies to forms with a smooth multiplier between two pairs of factors. -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set TensorProduct
open scoped SchwartzMap

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]

/-- averages commute with derivatives -/
lemma cv_dv (κ : 𝓢(ℂ, ℂ)) (f : smAlg Ω) (v : ℂ) : cv κ (dv v f.1) = dv v (cv κ f.1) := by
  funext ω
  obtain ⟨B, hB⟩ := smAlg.bm f
  obtain ⟨C, hC⟩ := smAlg.bm (dvs v f)
  have h1 := (cv_sm κ hB).line v ω
  refine HasDerivAt.unique (f := fun t : ℝ => cv κ f.1 ((t • v) +ᵥ ω)) ?_ h1
  have e : ∀ (g : Ω → ℂ) (t : ℝ), cv κ g ((t • v) +ᵥ ω) = ∫ y, κ y * g ((t • v) +ᵥ (y +ᵥ ω)) := fun g t => by
    rw [cv]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change κ y * g _ = κ y * g _
    rw [← add_vadd, ← add_vadd, add_comm]
  have e0 : cv κ (dv v f.1) ω = ∫ y, κ y * dv v f.1 (((0 : ℝ) • v) +ᵥ (y +ᵥ ω)) := by
    rw [← e, zero_smul, zero_vadd]
  rw [e0]
  simp only [e f.1]
  have hm : ∀ (g : smAlg Ω) (t : ℝ), AEStronglyMeasurable (fun y => κ y * g.1 ((t • v) +ᵥ (y +ᵥ ω))) volume := fun g t =>
    (κ.continuous.measurable.mul (g.2.meas.comp (measurable_const.vadd (measurable_id.vadd_const ω)))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun t y => κ y * dv v f.1 ((t • v) +ᵥ (y +ᵥ ω))) (bound := fun y => ‖κ y‖ * C) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun t => hm f t) ?_ (hm (dvs v f) 0) (Eventually.of_forall fun y t _ => ?_) (κ.integrable.norm.mul_const C) (Eventually.of_forall fun y t _ => ?_)).2
  · refine (κ.integrable.norm.mul_const B).mono' (hm f 0) (Eventually.of_forall fun y => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB.2 _) (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC.2 _) (norm_nonneg _)
  · exact (line_at f v (y +ᵥ ω) t).const_mul (κ y)

/-- the average as a linear map on smooth fields -/
noncomputable def cvL (κ : 𝓢(ℂ, ℂ)) : smAlg Ω →ₗ[ℂ] smAlg Ω where
  toFun f := cvs κ (smAlg.bm f).choose_spec
  map_add' f g := Subtype.ext (funext fun ω => cv_add κ (smAlg.bm f).choose_spec (smAlg.bm g).choose_spec ω)
  map_smul' c f := Subtype.ext (funext fun ω => cv_smul κ c f.1 ω)
lemma cvL_val (κ : 𝓢(ℂ, ℂ)) (f : smAlg Ω) : (cvL κ f).1 = cv κ f.1 := rfl
lemma cvL_derL (κ : 𝓢(ℂ, ℂ)) (a b : ℂ) (f : smAlg Ω) : cvL κ (derL a b f) = derL a b (cvL κ f) := by
  have h : ∀ v (f : smAlg Ω), cvL κ (dvs v f) = dvs v (cvL κ f) := fun v f => Subtype.ext (cv_dv κ f v)
  rw [derL_dvs, derL_dvs, map_add, map_smul, map_smul, h, h]
end

section alg
variable {A : Type*} [CommRing A] [Algebra ℂ A]
/-- the total derivative on `A ⊗ A` -/
noncomputable def dT (D : Derivation ℂ A A) : Derivation ℂ (A ⊗[ℂ] A) (A ⊗[ℂ] A) :=
  Derivation.mk' (LinearMap.rTensor A (D : A →ₗ[ℂ] A) + LinearMap.lTensor A (D : A →ₗ[ℂ] A)) fun u v => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' h h' => rw [add_mul, map_add, h, h', map_add]; simp only [smul_eq_mul]; ring
    | tmul x y =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' h h' => rw [mul_add, map_add, h, h', map_add]; simp only [smul_eq_mul]; ring
      | tmul x' y' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.add_tmul, TensorProduct.tmul_add, mul_add]
        rw [mul_comm x' (D x), mul_comm x' x, mul_comm y' y, mul_comm y' (D y)]; abel
lemma dT_tmul (D : Derivation ℂ A A) (x y : A) : dT D (x ⊗ₜ y) = D x ⊗ₜ y + x ⊗ₜ D y := rfl
end alg

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
/-- the bilinear trace -/
noncomputable def trT (κ : 𝓢(ℂ, ℂ)) : smAlg Ω ⊗[ℂ] smAlg Ω →ₗ[ℂ] ℂ := TensorProduct.lift ((LinearMap.mul ℂ (smAlg Ω)).compr₂ (meanL P) ∘ₗ cvL κ)
lemma trT_tmul (κ : 𝓢(ℂ, ℂ)) (x y : smAlg Ω) : trT P κ (x ⊗ₜ y) = meanL P (cvL κ x * y) := by simp [trT]
lemma trT_der (κ : 𝓢(ℂ, ℂ)) (a b : ℂ) (u : smAlg Ω ⊗[ℂ] smAlg Ω) : trT P κ (dT (derL a b) u) = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v h h' => rw [map_add, map_add, h, h', add_zero]
  | tmul x y =>
    rw [dT_tmul, map_add, trT_tmul, trT_tmul, cvL_derL, ← map_add]
    have h := meanL_der P a b (cvL κ x * y)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [← h]; congr 1; ring

/-- the differential algebra `A ⊗ A` with the bilinear trace -/
noncomputable def tenTr (κ : 𝓢(ℂ, ℂ)) : DiffTr (smAlg Ω ⊗[ℂ] smAlg Ω) where
  Z := dT (derL (-I) 1)
  W := dT (derL (-I) (-1))
  comm u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v h h' => simp only [map_add, h, h']
    | tmul x y => simp only [dT_tmul, map_add]; rw [derL_comm, derL_comm _ _ _ _ y]; abel
  tr := trT P κ
  tr_Z := trT_der P κ _ _
  tr_W := trT_der P κ _ _
end

/-- functoriality of the derivatives -/
lemma jet_hom {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (δ : DiffTr A) (δ' : DiffTr B) (φ : A →ₐ[ℂ] B) (hZ : ∀ a, δ'.Z (φ a) = φ (δ.Z a)) (hW : ∀ a, δ'.W (φ a) = φ (δ.W a))
    (j k : ℕ) (a : A) : δ'.jet j k (φ a) = φ (δ.jet j k a) := by
  have iW : ∀ (k : ℕ) (a : A), δ'.W^[k] (φ a) = φ (δ.W^[k] a) := fun k => by
    induction k with
    | zero => intro a; rfl
    | succ k ih => intro a; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hW, ih]
  have iZ : ∀ (k : ℕ) (a : A), δ'.Z^[k] (φ a) = φ (δ.Z^[k] a) := fun k => by
    induction k with
    | zero => intro a; rfl
    | succ k ih => intro a; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hZ, ih]
  rw [DiffTr.jet, DiffTr.jet, iW, iZ]
lemma shell_hom {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (δ : DiffTr A) (δ' : DiffTr B) (φ : A →ₐ[ℂ] B) (hZ : ∀ a, δ'.Z (φ a) = φ (δ.Z a)) (hW : ∀ a, δ'.W (φ a) = φ (δ.W a))
    (c : ℂ) (a : A) : δ'.Z (δ'.W (φ a)) - c • φ a = φ (δ.Z (δ.W a) - c • a) := by rw [hW, hZ, map_sub, map_smul]
/-- functoriality of the action -/
lemma act_hom {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (δ : DiffTr A) (δ' : DiffTr B) (φ : A →ₐ[ℂ] B) (hZ : ∀ a, δ'.Z (φ a) = φ (δ.Z a)) (hW : ∀ a, δ'.W (φ a) = φ (δ.W a))
    {I : Type*} [Fintype I] [DecidableEq I] (f : I → A) (m : MvPolynomial (I × Bool) ℂ) : δ'.act (fun i => φ (f i)) m = φ (δ.act f m) := by
  induction m using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [δ.act_monomial, δ'.act_monomial, map_smul, DiffTr.mon, DiffTr.mon, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => jet_hom δ δ' φ hZ hW _ _ _
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
lemma op_hom {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (δ : DiffTr A) (δ' : DiffTr B) (φ : A →ₐ[ℂ] B) (hZ : ∀ a, δ'.Z (φ a) = φ (δ.Z a)) (hW : ∀ a, δ'.W (φ a) = φ (δ.W a))
    (F : Polynomial ℝ) (a : A) : δ'.op F (φ a) = φ (δ.op F a) := by
  induction F using Polynomial.induction_on' generalizing a with
  | add p q hp hq => rw [δ.op_add, δ'.op_add, hp, hq, map_add]
  | monomial n c =>
    induction n generalizing a with
    | zero => rw [Polynomial.monomial_zero_left, δ.op_C, δ'.op_C, map_smul]
    | succ n ih =>
      have e : (Polynomial.monomial (n + 1) c : Polynomial ℝ) = Polynomial.monomial n c * Polynomial.X := by rw [Polynomial.monomial_mul_X]
      rw [e, δ.op_mul, δ'.op_mul, δ.op_X, δ'.op_X, hW, hZ, ih]

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
/-- `f₀ ⊗ 1, f₁ ⊗ 1, 1 ⊗ f₂, 1 ⊗ f₃` -/
noncomputable def F4 (f : Fin 4 → smAlg Ω) (i : Fin 4) : smAlg Ω ⊗[ℂ] smAlg Ω := 
  if i.1 < 2 then Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (B := smAlg Ω) (f i) else Algebra.TensorProduct.includeRight (R := ℂ) (A := smAlg Ω) (f i)

lemma ten_l (D : Derivation ℂ (smAlg Ω) (smAlg Ω)) (a : smAlg Ω) : dT D (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (B := smAlg Ω) a) = Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (B := smAlg Ω) (D a) := by
  rw [Algebra.TensorProduct.includeLeft_apply, dT_tmul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero, add_zero]; rfl
lemma ten_r (D : Derivation ℂ (smAlg Ω) (smAlg Ω)) (a : smAlg Ω) : dT D (Algebra.TensorProduct.includeRight (R := ℂ) (A := smAlg Ω) a) = Algebra.TensorProduct.includeRight (R := ℂ) (A := smAlg Ω) (D a) := by
  rw [Algebra.TensorProduct.includeRight_apply, dT_tmul, Derivation.map_one_eq_zero, TensorProduct.zero_tmul, zero_add]; rfl

/-- the bilinear trace of a product of two pair forms -/
lemma ten_pf (κ : 𝓢(ℂ, ℂ)) (f : Fin 4 → smAlg Ω) (G : Polynomial ℝ) (m m' : MvPolynomial (Fin 2 × Bool) ℂ) :
    (tenTr P κ).tr ((tenTr P κ).act (F4 f) (Polynomial.aeval (DiffTr.tt 0 1) G * DiffTr.pr 0 1 m * DiffTr.pr 2 3 m'))
      = meanL P (cvL κ ((fieldTr P).op G ((fieldTr P).act ![f 0, f 1] m)) * (fieldTr P).act ![f 2, f 3] m') := by
  rw [← (tenTr P κ).pf4 (by decide) (F4 f) G m m', DiffTr.bl]
  have e1 : ![F4 f 0, F4 f 1] = fun i => Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (B := smAlg Ω) ((![f 0, f 1] : Fin 2 → smAlg Ω) i) := by
    funext i; fin_cases i <;> rfl
  have e2 : ![F4 f 2, F4 f 3] = fun i => Algebra.TensorProduct.includeRight (R := ℂ) (A := smAlg Ω) ((![f 2, f 3] : Fin 2 → smAlg Ω) i) := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2, act_hom (fieldTr P) (tenTr P κ) _ (ten_l _) (ten_l _), act_hom (fieldTr P) (tenTr P κ) _ (ten_r _) (ten_r _), op_hom (fieldTr P) (tenTr P κ) _ (ten_l _) (ten_l _)]
  rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact trT_tmul P κ _ _

variable {P}
/-- Hölder's inequality for the bilinear trace -/
lemma ten_holder (κ : 𝓢(ℂ, ℂ)) (f : Fin 4 → smAlg Ω) {e : Fin 4 → ℝ} (he : ∀ i, 0 < e i) (hs : ∑ i, e i = 1) :
    ‖meanL P (cvL κ (f 0 * f 1) * (f 2 * f 3))‖ ≤ (∫⁻ y, ‖κ y‖ₑ).toReal * ∏ i, np P (ENNReal.ofReal (1 / e i)) (f i) := by
  set N := ∏ i, eLpNorm (f i).1 (ENNReal.ofReal (1 / e i)) P with hN
  have mv : ∀ g : smAlg Ω, Measurable fun q : Ω × ℂ => ‖g.1 (q.2 +ᵥ q.1)‖ₑ := fun g => (g.2.meas.comp (measurable_snd.vadd measurable_fst)).enorm
  have mk : Measurable fun q : Ω × ℂ => ‖κ q.2‖ₑ := (κ.continuous.measurable.comp measurable_snd).enorm
  have h1 : ‖meanL P (cvL κ (f 0 * f 1) * (f 2 * f 3))‖ₑ ≤ (∫⁻ y, ‖κ y‖ₑ) * N := by
    calc ‖meanL P (cvL κ (f 0 * f 1) * (f 2 * f 3))‖ₑ ≤ ∫⁻ ω, ‖cv κ (f 0 * f 1 : smAlg Ω).1 ω * ((f 2).1 ω * (f 3).1 ω)‖ₑ ∂P := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ ω, (∫⁻ y, ‖κ y‖ₑ * (‖(f 0).1 (y +ᵥ ω)‖ₑ * ‖(f 1).1 (y +ᵥ ω)‖ₑ) * (‖(f 2).1 ω‖ₑ * ‖(f 3).1 ω‖ₑ)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [enorm_mul, enorm_mul, lintegral_mul_const' _ _ (by finiteness)]
        refine mul_le_mul_left ((enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y => ?_)) _
        rw [enorm_mul]
        congr 1
        exact enorm_mul _ _
      _ = ∫⁻ y, ∫⁻ ω, ‖κ y‖ₑ * (‖(f 0).1 (y +ᵥ ω)‖ₑ * ‖(f 1).1 (y +ᵥ ω)‖ₑ) * (‖(f 2).1 ω‖ₑ * ‖(f 3).1 ω‖ₑ) ∂P := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (mk.mul ((mv _).mul (mv _))).mul (((f 2).2.meas.enorm.comp measurable_fst).mul ((f 3).2.meas.enorm.comp measurable_fst))
      _ ≤ ∫⁻ y, ‖κ y‖ₑ * N := by
        refine lintegral_mono fun y => ?_
        set g : Fin 4 → Ω → ℂ := ![fun ω => (f 0).1 (y +ᵥ ω), fun ω => (f 1).1 (y +ᵥ ω), (f 2).1, (f 3).1] with hg
        have mg : ∀ i, Measurable (g i) := fun i => by
          fin_cases i
          · exact (f 0).2.meas.comp (measurable_const_vadd y)
          · exact (f 1).2.meas.comp (measurable_const_vadd y)
          · exact (f 2).2.meas
          · exact (f 3).2.meas
        have e1 : ∀ ω, ‖κ y‖ₑ * (‖(f 0).1 (y +ᵥ ω)‖ₑ * ‖(f 1).1 (y +ᵥ ω)‖ₑ) * (‖(f 2).1 ω‖ₑ * ‖(f 3).1 ω‖ₑ) = ‖κ y‖ₑ * ∏ i, ‖g i ω‖ₑ := fun ω => by
          rw [Fin.prod_univ_four]
          change _ = ‖κ y‖ₑ * (‖(f 0).1 (y +ᵥ ω)‖ₑ * ‖(f 1).1 (y +ᵥ ω)‖ₑ * ‖(f 2).1 ω‖ₑ * ‖(f 3).1 ω‖ₑ); ring
        simp only [e1]
        rw [lintegral_const_mul' _ _ (by finiteness)]
        refine mul_le_mul_right ((holder_prod (P := P) mg he hs).trans_eq ?_) _
        have hinv : ∀ (h : smAlg Ω) (p : ENNReal), eLpNorm (fun ω => h.1 (y +ᵥ ω)) p P = eLpNorm h.1 p P := fun h p =>
          eLpNorm_comp_measurePreserving h.2.meas.aestronglyMeasurable (mp_vadd P y)
        rw [hN, Fin.prod_univ_four, Fin.prod_univ_four]
        change eLpNorm (fun ω => (f 0).1 (y +ᵥ ω)) _ P * eLpNorm (fun ω => (f 1).1 (y +ᵥ ω)) _ P * _ * _ = _
        rw [hinv, hinv]; rfl
      _ = _ := lintegral_mul_const' _ _ (ENNReal.prod_ne_top fun i _ => np_ne _ (f i))
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (kk_ne κ) (ENNReal.prod_ne_top fun i _ => np_ne _ (f i))) h1
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_prod] at h2
  exact h2

/-- the defect in one factor -/
lemma F4_upd (κ : 𝓢(ℂ, ℂ)) (f : Fin 4 → smAlg Ω) (ρ : ℝ) (i : Fin 4) :
    Function.update (F4 f) i ((tenTr P κ).Z ((tenTr P κ).W (F4 f i)) - (ρ : ℂ) • F4 f i) = F4 (Function.update f i (shellOp P ρ (f i))) := by
  funext l
  by_cases hl : l = i
  · subst hl
    rw [Function.update_self, F4, F4, Function.update_self]
    by_cases h : l.1 < 2
    · rw [if_pos h, if_pos h]; exact shell_hom (fieldTr P) (tenTr P κ) _ (ten_l _) (ten_l _) _ _
    · rw [if_neg h, if_neg h]; exact shell_hom (fieldTr P) (tenTr P κ) _ (ten_r _) (ten_r _) _ _
  · rw [Function.update_of_ne hl, F4, F4, Function.update_of_ne hl]
lemma F4_mon (κ : 𝓢(ℂ, ℂ)) (g : Fin 4 → smAlg Ω) (s : Fin 4 × Bool →₀ ℕ) (u : Fin 4 → smAlg Ω) (hu : ∀ l, u l = (fieldTr P).jet (s (l, false)) (s (l, true)) (g l)) :
    (tenTr P κ).tr ((tenTr P κ).mon (F4 g) s) = meanL P (cvL κ (u 0 * u 1) * (u 2 * u 3)) := by
  have h0 : ∀ i : Fin 4, i.1 < 2 → (tenTr P κ).jet (s (i, false)) (s (i, true)) (F4 g i) = u i ⊗ₜ 1 := fun i h => by
    rw [F4, if_pos h, jet_hom (fieldTr P) (tenTr P κ) _ (ten_l _) (ten_l _), hu]; rfl
  have h1 : ∀ i : Fin 4, ¬ i.1 < 2 → (tenTr P κ).jet (s (i, false)) (s (i, true)) (F4 g i) = 1 ⊗ₜ u i := fun i h => by
    rw [F4, if_neg h, jet_hom (fieldTr P) (tenTr P κ) _ (ten_r _) (ten_r _), hu]; rfl
  rw [DiffTr.mon, Fin.prod_univ_four, h0 0 (by decide), h0 1 (by decide), h1 2 (by decide), h1 3 (by decide), Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one, one_mul]
  exact trT_tmul P κ _ _

/-- **forms with a smooth multiplier between the pairs and symbol in the ideal** -/
theorem ten_est.{u} {e₀ e₁ : ℝ} (h0 : 0 < e₀) (h0' : e₀ ≤ 1) (h1 : 0 < e₁) (h1' : e₁ ≤ 1) (hs : e₀ + 3 * e₁ = 1) (κ : 𝓢(ℂ, ℂ))
    {ρ : Fin 4 → ℝ} (c : Fin 4 → Cut0) {m : MvPolynomial (Fin 4 × Bool) ℂ} (hm : m ∈ cirIdeal ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (f : Fin 4 → smAlg Ω), (∀ i, Rp (c i) (f i)) →
      ‖(tenTr P κ).tr ((tenTr P κ).act (F4 f) m)‖ ≤ K * ∑ i, Nn P e₀ e₁ ρ f i := by
  have hkk : 0 ≤ (∫⁻ y, ‖κ y‖ₑ).toReal := ENNReal.toReal_nonneg
  obtain ⟨K, hK, h⟩ := ideal_sum.{u} hm (fun s => (∫⁻ y, ‖κ y‖ₑ).toReal * ∏ l, Cj (c l) (s (l, false)) (s (l, true))) fun s => mul_nonneg hkk (Finset.prod_nonneg fun _ _ => Cj_nonneg _ _ _)
  refine ⟨K, hK, fun Ω _ _ _ P _ _ f hf => h _ (tenTr P κ) (F4 f) (Nn P e₀ e₁ ρ f) (fun i s => ?_) (Nn_nonneg _ _ _ _)⟩
  rw [F4_upd, F4_mon κ _ s _ fun l => rfl, mul_assoc]
  refine (ten_holder κ (fun l => (fieldTr P).jet (s (l, false)) (s (l, true)) (Function.update f i (shellOp P (ρ i) (f i)) l)) (e := ex2 e₀ e₁ i) (fun l => ?_) (ex2_sum (by simpa using by linarith) i)).trans (mul_le_mul_of_nonneg_left (jets_le h0 h0' h1 h1' hf i s) hkk)
  rw [ex2]; split_ifs <;> assumption
end
end Dodecagonal
