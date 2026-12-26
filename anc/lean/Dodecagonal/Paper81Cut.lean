import Dodecagonal.Paper81Nul
import Dodecagonal.Paper81Sq

/-! # Changing the cut-off function

The terms with `Z_n` and the term `- χ² K` of `G̃` cancel away from the frequency `0`, so replacing the cut-off `c` by `χ₀` with `c(0) = χ₀(0) = 1` changes
`Σ_t` only by a form that vanishes on the circles. -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap ENNReal InnerProductSpace TensorProduct
open Rep

namespace P81
section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {a b x y : smAlg Ω}

lemma cj_cj (x : smAlg Ω) : cj (cj x) = x := Subtype.ext (funext fun ω => Complex.conj_conj _)
lemma bl_mult (F : Polynomial ℝ) (x y : smAlg Ω) : (fieldTr P).bl F x y = ⟪cl P (cj y), mult (R2 P) (fun τ => F.eval τ) (cl P x)⟫_ℂ := by
  rw [DiffTr.bl, mul_comm]
  change _ = ⟪cl P (cj y), (R2 P).sp (cl P x) fun k => ((F.eval (‖k‖ ^ 2) : ℝ) : ℂ)⟫_ℂ
  rw [← (op_sp (P := P) F x).2, inner_cl, cj_cj]; rfl
lemma mult_symm_re {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X} {h : ℝ → ℝ} (hh : Lb h) {f g : X} (hf : R.Con f Bal) (hg : R.Con g Bal) :
    (⟪f, mult R h g⟫_ℂ).re = (⟪g, mult R h f⟫_ℂ).re := by
  rw [mult_bd hh hf subset_rfl, mult_bd hh hg subset_rfl, rs_symm_re hh.bmr]

/-- the spectrum of bilinear expressions -/
lemma con_act {S : Set ℂ} (hS : MeasurableSet S) {c c' : Cut0} (H : ∀ f g : smAlg Ω, Rp c f → Rp c' g → (R2 P).Con (cl P (f * g)) S) (hx : Rp c x) (hy : Rp c' y) (p : MvPolynomial (Fin 2 × Bool) ℂ) :
    (R2 P).Con (cl P ((fieldTr P).act ![x, y] p)) S := by
  have jr : ∀ {c : Cut0} {f : smAlg Ω} (_ : Rp c f) (j k : ℕ), Rp c ((fieldTr P).jet j k f) := by
    intro c f hf j k
    have h1 : ∀ k, Rp c ((fieldTr P).W^[k] f) := fun k => by
      induction k with
      | zero => exact hf
      | succ k ih => rw [Function.iterate_succ_apply']; exact ih.derL _ _
    change Rp c ((fieldTr P).Z^[j] ((fieldTr P).W^[k] f))
    induction j with
    | zero => exact h1 k
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.derL _ _
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [DiffTr.act_monomial, map_smul]
    refine Rep.Con.smul hS ?_ _
    rw [DiffTr.mon, Fin.prod_univ_two]
    exact H _ _ (jr hx _ _) (jr hy _ _)
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hS hq

lemma ShA_bal : ShA ⊆ Bal := fun k hk => by have : ‖k‖ ^ 2 ≤ 4001 / 1000 := hk; show ‖k‖ ^ 2 ≤ 16; linarith
lemma Sq_bal : Sq ⊆ Bal := fun k hk => by have : ‖k‖ ^ 2 ≤ 14929 / 1000 := hk; show ‖k‖ ^ 2 ≤ 16; linarith
lemma Ss_bal : Ss ⊆ Bal := fun k hk => by have := hk.2; show ‖k‖ ^ 2 ≤ 16; linarith
/-- bilinear expressions in one of the two components -/
lemma con_act_same (n : Near2 a b) (t : Bool) (p : MvPolynomial (Fin 2 × Bool) ℂ) : (R2 P).Con (cl P ((fieldTr P).act ![cond t b a, cond t b a] p)) Bal := by
  cases t
  · exact (con_act mS1 (fun f g => con_aa) n.pa n.pa p).mono ShA_bal
  · exact (con_act mSq (fun f g => con_bb) n.pb n.pb p).mono Sq_bal
lemma con_same (n : Near2 a b) (t : Bool) : (R2 P).Con (cl P (cond t b a * cond t b a)) Bal := by
  have := con_act_same (P := P) n t 1
  rwa [DiffTr.act_pair] at this

/-- the part of `Σ_t` that contains the cut-off, for one pair of indices -/
noncomputable def Lam (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (k : Polynomial ℝ) (M : ℕ) (κ : ℕ → ℝ) (s s' : ℝ) (φ : ℝ → ℝ) (u v : smAlg Ω) : ℝ :=
  -(⟪cl P (u * u), mult (R2 P) (fun τ => φ τ * k.eval τ) (cl P (v * v))⟫_ℂ).re
    + ∑ m ∈ Finset.range M, κ m * (⟪cl P ((fieldTr P).zm s false m u u), mult (R2 P) φ (cl P ((fieldTr P).zm s' false m v v))⟫_ℂ).re

lemma cond_real (n : Near2 a b) (t : Bool) : cj (cond t b a) = cond t b a := by cases t; exacts [n.ra, n.rb]
lemma cj_zm_same (n : Near2 a b) (t : Bool) (s : ℝ) (e : Bool) (m : ℕ) : cj ((fieldTr P).zm s e m (cond t b a) (cond t b a)) = (fieldTr P).zm s (!e) m (cond t b a) (cond t b a) := by
  rw [cj_zm, cond_real n]

/-- polynomial cut-offs -/
lemma Lam_poly (n : Near2 a b) (p k c : Polynomial ℝ) (M : ℕ) (κ : ℕ → ℝ) (s s' : ℝ) (t t' : Bool) :
    ((fieldTr P).BF p k c M κ s s' (cond t b a) (cond t b a) (cond t' b a) (cond t' b a) - (fieldTr P).bl p (cond t b a * cond t b a) (cond t' b a * cond t' b a)).re
      = Lam P k M κ s s' (fun τ => (c.eval τ) ^ 2) (cond t b a) (cond t' b a) := by
  have hr : ∀ t, cj (cond t b a * cond t b a) = cond t b a * cond t b a := fun t => by rw [cj_mul, cond_real n]
  have cz : ∀ t s e m, (R2 P).Con (cl P ((fieldTr P).zm s e m (cond t b a) (cond t b a))) Bal := fun t s e m => con_act_same n t _
  have lc : ∀ F : Polynomial ℝ, Lb fun τ => F.eval τ := fun F => Lb.of_cont F.continuous
  rw [DiffTr.BF, DiffTr.bl_sub, add_sub_right_comm, sub_sub_cancel_left, add_re, neg_re, re_sum, Lam]
  congr 1
  · congr 1
    rw [bl_mult, hr, mult_symm_re (lc _) (con_same n _) (con_same n _)]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [re_ofReal_mul, add_re, (fieldTr P).bl_symm _ ((fieldTr P).zm s true m _ _), bl_mult, bl_mult, cj_zm_same n, cj_zm_same n, Bool.not_true, mult_symm_re (lc _) (cz _ _ _ _) (cz _ _ _ _)]
    simp only [Polynomial.eval_pow]; ring

lemma Lam_sub (n : Near2 a b) (k : Polynomial ℝ) (M : ℕ) (κ : ℕ → ℝ) (s s' : ℝ) {φ φ' : ℝ → ℝ} (h : Lb φ) (h' : Lb φ') (t t' : Bool) :
    Lam P k M κ s s' φ (cond t b a) (cond t' b a) - Lam P k M κ s s' φ' (cond t b a) (cond t' b a) = Lam P k M κ s s' (fun τ => φ τ - φ' τ) (cond t b a) (cond t' b a) := by
  have key : ∀ {φ φ' : ℝ → ℝ} (_ : Lb φ) (_ : Lb φ') {g : Lp ℂ 2 P} (_ : (R2 P).Con g Bal) (f : Lp ℂ 2 P),
      (⟪f, mult (R2 P) (fun τ => φ τ - φ' τ) g⟫_ℂ).re = (⟪f, mult (R2 P) φ g⟫_ℂ).re - (⟪f, mult (R2 P) φ' g⟫_ℂ).re := by
    intro φ φ' h h' g hg f
    rw [mult_bd h hg subset_rfl, mult_bd h' hg subset_rfl, mult_bd (h.sub h') hg subset_rfl, ← sub_re, ← inner_sub_right]
    have e : bd (fun τ => φ τ - φ' τ) = fun k => bd φ k + (-1 : ℝ) * bd φ' k := by
      funext k
      by_cases hk : k ∈ Bal
      · simp only [bd, indicator_of_mem hk]; ring
      · simp only [bd, indicator_of_notMem hk]; ring
    rw [e, (R2 P).rs_add h.bmr (bmr_smul h'.bmr _), rs_smul' h'.bmr]
    congr 2; push_cast; module
  have lk : Lb fun τ => k.eval τ := Lb.of_cont k.continuous
  simp only [Lam]
  simp only [sub_mul]
  have cz : ∀ t s e m, (R2 P).Con (cl P ((fieldTr P).zm s e m (cond t b a) (cond t b a))) Bal := fun t s e m => con_act_same n t _
  rw [key (h.mul lk) (h'.mul lk) (con_same n _)]
  simp only [key h h' (cz _ _ _ _), mul_sub, Finset.sum_sub_distrib]; ring

/-- multipliers with smooth symbols -/
lemma cvL_mult {m : Cut0} {h : ℝ → ℝ} (hm : ∀ k ∈ Bal, m.f k = ((h (‖k‖ ^ 2) : ℝ) : ℂ)) (F : Polynomial ℝ) (hx : (R2 P).Con (cl P x) Bal) :
    cl P (cvL m.kr ((fieldTr P).op F x)) = mult (R2 P) (fun τ => h τ * F.eval τ) (cl P x) := by
  obtain ⟨B, hB⟩ := smAlg.bm ((fieldTr P).op F x)
  have e : cvL m.kr ((fieldTr P).op F x) = cvs m.kr hB := Subtype.ext (cvL_val _ _)
  obtain ⟨h1, h2⟩ := op_sp (P := P) F x
  have h3 := (R2 P).op_sp (m.kr.integrable (μ := volume)) h1
  rw [e, cl_cv, h2, h3, mult, rs]
  refine (R2 P).sp_congr ((R2 P).ft_memLp m.kr.integrable h1) ?_
  filter_upwards [hx] with k hk
  rw [m.ft_kr, hm k hk]; push_cast; rfl

lemma cj_cvL {κ : 𝓢(ℂ, ℂ)} (hκ : ∀ y, (starRingEnd ℂ) (κ y) = κ y) (x : smAlg Ω) : cj (cvL κ x) = cvL κ (cj x) := by
  refine Subtype.ext (funext fun ω => ?_)
  change (starRingEnd ℂ) ((cvL κ x).1 ω) = (cvL κ (cj x)).1 ω
  rw [cvL_val, cvL_val]
  change (starRingEnd ℂ) (∫ y, κ y * x.1 (y +ᵥ ω)) = ∫ y, κ y * (cj x).1 (y +ᵥ ω)
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [map_mul, hκ]; rfl)
lemma mean_cj (x : smAlg Ω) : meanL P (cj x) = (starRingEnd ℂ) (meanL P x) := integral_conj

/-- the symbol of the change of the cut-off -/
noncomputable def cutp (k : Polynomial ℝ) (M : ℕ) (κ : ℕ → ℝ) (s s' : ℝ) : MvPolynomial (Fin 4 × Bool) ℂ := DiffTr.tt 0 1 * DiffTr.bfp 0 k 1 M κ s s' 0 1 2 3

/-- **the change of the cut-off as a form with a smooth multiplier** -/
lemma Lam_ten (n : Near2 a b) {m : Cut0} {h : ℝ → ℝ} (lh : Lb h) (hm : ∀ k ∈ Bal, m.f k = ((h (‖k‖ ^ 2) : ℝ) : ℂ)) (hr : ∀ y, (starRingEnd ℂ) (m.kr y) = m.kr y)
    (k : Polynomial ℝ) (M : ℕ) (κ : ℕ → ℝ) (s s' : ℝ) (t t' : Bool) :
    ((tenTr P m.kr).tr ((tenTr P m.kr).act (F4 fun i => cond ((![t, t, t', t'] : Fin 4 → Bool) i) b a) (cutp k M κ s s'))).re = Lam P k M κ s s' (fun τ => h τ * τ) (cond t b a) (cond t' b a) := by
  set f : Fin 4 → smAlg Ω := fun i => cond ((![t, t, t', t'] : Fin 4 → Bool) i) b a with hf
  have f0 : f 0 = cond t b a := rfl
  have f1 : f 1 = cond t b a := rfl
  have f2 : f 2 = cond t' b a := rfl
  have f3 : f 3 = cond t' b a := rfl
  have hrr : ∀ t, cj (cond t b a * cond t b a) = cond t b a * cond t b a := fun t => by rw [cj_mul, cond_real n]
  have cz : ∀ t s e m, (R2 P).Con (cl P ((fieldTr P).zm s e m (cond t b a) (cond t b a))) Bal := fun t s e m => con_act_same n t _
  have lc : ∀ F : Polynomial ℝ, Lb fun τ => F.eval τ := fun F => Lb.of_cont F.continuous
  have e1 : cutp k M κ s s' = Polynomial.aeval (DiffTr.tt 0 1) (-(Polynomial.X * k)) * DiffTr.pr 0 1 1 * DiffTr.pr 2 3 1
      + ∑ j ∈ Finset.range M, ((κ j / 2 : ℝ) : ℂ) • (Polynomial.aeval (DiffTr.tt 0 1) (Polynomial.X : Polynomial ℝ) * DiffTr.pr 0 1 (DiffTr.zp s false j) * DiffTr.pr 2 3 (DiffTr.zp s' true j)
        + Polynomial.aeval (DiffTr.tt 0 1) (Polynomial.X : Polynomial ℝ) * DiffTr.pr 0 1 (DiffTr.zp s true j) * DiffTr.pr 2 3 (DiffTr.zp s' false j)) := by
    rw [cutp, DiffTr.bfp, mul_add, Finset.mul_sum]
    congr 1
    · simp only [map_one, one_pow, one_mul, zero_sub, map_neg, map_mul, Polynomial.aeval_X, mul_one, mul_neg]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm]; congr 1
      simp only [map_one, one_pow, Polynomial.aeval_X, one_mul]; ring
  have mm : ∀ (F : Polynomial ℝ) (x y : smAlg Ω), (R2 P).Con (cl P x) Bal → meanL P (cvL m.kr ((fieldTr P).op F x) * y) = ⟪cl P (cj y), mult (R2 P) (fun τ => h τ * F.eval τ) (cl P x)⟫_ℂ := fun F x y hx => by
    rw [← cvL_mult hm F hx, inner_cl, cj_cj, mul_comm]
  rw [e1, map_add, map_add, map_sum, map_sum, ten_pf, f0, f1, f2, f3, DiffTr.act_pair, DiffTr.act_pair, mm _ _ _ (con_same n _), hrr, add_re, re_sum, Lam]
  congr 1
  · rw [mult_symm_re (lh.mul (lc _)) (con_same n _) (con_same n _)]
    have lk : Lb fun τ => h τ * τ * k.eval τ := (lh.mul (Lb.of_cont continuous_id)).mul (lc k)
    have e2 : mult (R2 P) (fun τ => h τ * (-(Polynomial.X * k)).eval τ) (cl P (cond t' b a * cond t' b a)) = -mult (R2 P) (fun τ => h τ * τ * k.eval τ) (cl P (cond t' b a * cond t' b a)) := by
      rw [mult_bd (lh.mul (lc _)) (con_same n _) subset_rfl, mult_bd lk (con_same n _) subset_rfl]
      have e3 : bd (fun τ => h τ * (-(Polynomial.X * k)).eval τ) = fun x => (-1 : ℝ) * bd (fun τ => h τ * τ * k.eval τ) x := by
        funext x
        by_cases hx : x ∈ Bal
        · simp only [bd, indicator_of_mem hx, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_X]; ring
        · simp only [bd, indicator_of_notMem hx, mul_zero]
      rw [e3, rs_smul' lk.bmr]; push_cast; module
    rw [e2, inner_neg_right, neg_re]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have e4 : ∀ e e', (tenTr P m.kr).tr ((tenTr P m.kr).act (F4 f) (Polynomial.aeval (DiffTr.tt 0 1) (Polynomial.X : Polynomial ℝ) * DiffTr.pr 0 1 (DiffTr.zp s e j) * DiffTr.pr 2 3 (DiffTr.zp s' e' j)))
        = meanL P (cvL m.kr ((fieldTr P).op Polynomial.X ((fieldTr P).zm s e j (cond t b a) (cond t b a))) * (fieldTr P).zm s' e' j (cond t' b a) (cond t' b a)) := fun e e' => by
      rw [ten_pf]; rfl
    have e5 : meanL P (cvL m.kr ((fieldTr P).op Polynomial.X ((fieldTr P).zm s true j (cond t b a) (cond t b a))) * (fieldTr P).zm s' false j (cond t' b a) (cond t' b a))
        = (starRingEnd ℂ) (meanL P (cvL m.kr ((fieldTr P).op Polynomial.X ((fieldTr P).zm s false j (cond t b a) (cond t b a))) * (fieldTr P).zm s' true j (cond t' b a) (cond t' b a))) := by
      rw [← mean_cj, cj_mul, cj_cvL hr, cj_op, cj_zm_same n, cj_zm_same n]; rfl
    have hs : ∀ (c : ℂ) (x : smAlg Ω ⊗[ℂ] smAlg Ω), (tenTr P m.kr).tr (c • x) = c * (tenTr P m.kr).tr x := fun c x => by rw [map_smul, smul_eq_mul]
    rw [map_smul, hs, map_add, map_add, e4, e4, e5, re_ofReal_mul, add_re, conj_re, mm _ _ _ (cz _ _ _ _), cj_zm_same n, Bool.not_true, mult_symm_re (lh.mul (lc _)) (cz _ _ _ _) (cz _ _ _ _)]
    simp only [Polynomial.eval_X]; ring
end
end P81
end Dodecagonal
