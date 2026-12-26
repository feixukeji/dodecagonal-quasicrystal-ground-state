import Dodecagonal.PtBound
import Dodecagonal.Finite
import Dodecagonal.Tight

/-! # The near-shell part of a bounded field -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped SchwartzMap InnerProductSpace ENNReal

/-! ### Real kernels -/

lemma Cut0.kr_real (m : Cut0) (hr : ∀ k, (starRingEnd ℂ) (m.f k) = m.f k) (he : ∀ k, m.f (-k) = m.f k) (y : ℂ) : (starRingEnd ℂ) (m.kr y) = m.kr y := by
  rw [m.kr_apply', Complex.real_smul, map_mul, conj_ofReal, ← integral_conj]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [map_mul, hr, he, ← Complex.exp_conj, conj_I, map_neg, conj_ofReal, inner_neg_left, ofReal_neg, neg_neg]
  ring_nf

/-- the real radial profile -/
noncomputable def rbp (c a b : ℝ) (ha : 0 < a) (hab : a < b) (k : ℂ) : ℝ := (⟨a, b, ha, hab⟩ : ContDiffBump c) (‖k‖ ^ 2)
section rbp
variable {c a b : ℝ} {ha : 0 < a} {hab : a < b}
lemma rcut_f (k : ℂ) : (rcut c a b ha hab).f k = (rbp c a b ha hab k : ℂ) := rfl
lemma rbp_nonneg (k : ℂ) : 0 ≤ rbp c a b ha hab k := ContDiffBump.nonneg _
lemma rbp_le (k : ℂ) : rbp c a b ha hab k ≤ 1 := ContDiffBump.le_one _
lemma rbp_one {k : ℂ} (h : |‖k‖ ^ 2 - c| ≤ a) : rbp c a b ha hab k = 1 := by
  have := rcut_one (ha := ha) (hab := hab) h; rw [rcut_f] at this; exact_mod_cast this
lemma rbp_zero {k : ℂ} (h : b ≤ |‖k‖ ^ 2 - c|) : rbp c a b ha hab k = 0 := by
  have := rcut_zero (ha := ha) (hab := hab) h; rw [rcut_f] at this; exact_mod_cast this
lemma rbp_meas : Measurable (rbp c a b ha hab) := (ContDiffBump.continuous _).measurable.comp nsq_cont.measurable
lemma rcut_kr_real (y : ℂ) : (starRingEnd ℂ) ((rcut c a b ha hab).kr y) = (rcut c a b ha hab).kr y :=
  Cut0.kr_real _ (fun k => by rw [rcut_f, conj_ofReal]) (fun k => by rw [rcut_f, rcut_f, rbp, rbp, norm_neg]) y
end rbp

/-- the cut-offs that define the near-shell part -/
noncomputable def zet1 : Cut0 := rcut 1 (1 / 200000) (1 / 100000) (by norm_num) (by norm_num)
noncomputable def zetr : Cut0 := rcut rr (1 / 200000) (1 / 100000) (by norm_num) (by norm_num)
noncomputable def z1 : ℂ → ℝ := rbp 1 (1 / 200000) (1 / 100000) (by norm_num) (by norm_num)
noncomputable def zr : ℂ → ℝ := rbp rr (1 / 200000) (1 / 100000) (by norm_num) (by norm_num)
lemma zet1_f (k : ℂ) : zet1.f k = (z1 k : ℂ) := rfl
lemma zetr_f (k : ℂ) : zetr.f k = (zr k : ℂ) := rfl

/-- `χ = χ₁ + χ_q` -/
noncomputable def chi (k : ℂ) : ℝ := z1 k + zr k

lemma Q_rr : Q = rr := rfl

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {φ : Ω → ℂ} {B : ℝ}

/-- averages of a bounded function are multipliers of its class -/
lemma cl_cv' (κ : 𝓢(ℂ, ℂ)) (hB : Bm B φ) {g : Lp ℂ 2 P} (hg : g =ᵐ[P] φ) : cl P (cvs κ hB) = (R2 P).op volume κ g := by
  apply Lp.ext
  have h1 := op_coe (P := P) (κ.integrable (μ := volume)) g
  have h2 : ∀ᵐ ω ∂P, ∀ᵐ y ∂(volume : Measure ℂ), g (y +ᵥ ω) = φ (y +ᵥ ω) := by
    have hm : MeasurableSet {x : ℂ × Ω | g (x.1 +ᵥ x.2) = φ (x.1 +ᵥ x.2)} := by
      have hv : Measurable fun x : ℂ × Ω => x.1 +ᵥ x.2 := measurable_fst.vadd measurable_snd
      exact measurableSet_eq_fun ((Lp.stronglyMeasurable g).measurable.comp hv) (hB.1.comp hv)
    exact (Measure.ae_ae_comm hm).1 (Eventually.of_forall fun y => ae_shift P y hg)
  filter_upwards [cl_coe (P := P) (cvs κ hB), h1, h2] with ω e1 e2 e3
  rw [e1, e2]
  exact integral_congr_ae (e3.mono fun y hy => by simp only [hy])
lemma cl_cut (m : Cut0) (hB : Bm B φ) {g : Lp ℂ 2 P} (hg : g =ᵐ[P] φ) : cl P (cvs m.kr hB) = (R2 P).sp g m.f := by
  rw [cl_cv' _ hB hg, (R2 P).op_eq_sp m.kr.integrable]; congr 1; funext k; exact m.ft_kr k

lemma Cut0.bmu (m : Cut0) : Rep.Bmu m.f := by
  obtain ⟨C, hC⟩ := m.smooth.continuous.bounded_above_of_compact_support m.supp
  exact ⟨m.smooth.continuous.measurable, C, hC⟩

lemma cvs_rp (m m' : Cut0) (h : ∀ k, m.f k ≠ 0 → m'.f k = 1) (hB : Bm B φ) : Rp m' (cvs m.kr hB) := fun ω => by
  have := Cut0.cv_rep m m' (c := 1) (fun k => by
    by_cases hk : m.f k = 0
    · rw [hk]; ring
    · rw [h k hk]) hB ω
  rw [one_mul] at this; exact this

lemma cvs_real {κ : 𝓢(ℂ, ℂ)} (hκ : ∀ y, (starRingEnd ℂ) (κ y) = κ y) (hB : Bm B φ) (hφ : ∀ ω, (starRingEnd ℂ) (φ ω) = φ ω) : cj (cvs κ hB) = cvs κ hB := by
  refine Subtype.ext (funext fun ω => ?_)
  change (starRingEnd ℂ) (∫ y, κ y * φ (y +ᵥ ω)) = ∫ y, κ y * φ (y +ᵥ ω)
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [map_mul, hκ, hφ])

/-- the two near-shell components -/
noncomputable def ua (hB : Bm B φ) : smAlg Ω := cvs zet1.kr hB
noncomputable def ub (hB : Bm B φ) : smAlg Ω := cvs zetr.kr hB
theorem near2 (hB : Bm B φ) (hφ : ∀ ω, (starRingEnd ℂ) (φ ω) = φ ω) : Near2 (ua hB) (ub hB) where
  ra := cvs_real (rcut_kr_real) hB hφ
  rb := cvs_real (rcut_kr_real) hB hφ
  pa := cvs_rp _ _ (fun k hk => rcut_one (rcut_ne hk).le) hB
  pb := cvs_rp _ _ (fun k hk => rcut_one (rcut_ne hk).le) hB

/-- the constant of the cut-offs -/
noncomputable def Kc : ℝ := max (∫ y, ‖zet1.kr y‖) (∫ y, ‖zetr.kr y‖)
lemma Kc_nonneg : 0 ≤ Kc := (integral_nonneg fun _ => norm_nonneg _).trans (le_max_left _ _)
lemma ua_le (hB : Bm B φ) (h0 : 0 ≤ B) (ω : Ω) : ‖(ua hB).1 ω‖ ≤ B * Kc := (cv_norm_le _ hB ω).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) h0)
lemma ub_le (hB : Bm B φ) (h0 : 0 ≤ B) (ω : Ω) : ‖(ub hB).1 ω‖ ≤ B * Kc := (cv_norm_le _ hB ω).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)

/-- the norm of a polynomial of the Laplacian -/
lemma nsq_op {g : Lp ℂ 2 P} {m : ℂ → ℂ} (hm : MemLp m 2 ((R2 P).spec g)) {a : smAlg Ω} (e : cl P a = (R2 P).sp g m) (F : Polynomial ℝ) :
    Integrable (fun k => ‖m k‖ ^ 2 * (F.eval (‖k‖ ^ 2)) ^ 2) ((R2 P).spec g) ∧ ‖cl P ((fieldTr P).op F a)‖ ^ 2 = ∫ k, ‖m k‖ ^ 2 * (F.eval (‖k‖ ^ 2)) ^ 2 ∂((R2 P).spec g) := by
  obtain ⟨h1, h2⟩ := op_sp (P := P) F a
  rw [h2, (R2 P).norm_sp_sq h1]
  have h3 := h1.integrable_norm_pow (two_ne_zero)
  rw [e, (R2 P).spec_sp hm] at h3 ⊢
  have hmm : AEMeasurable (fun k => ENNReal.ofReal (‖m k‖ ^ 2)) ((R2 P).spec g) := (hm.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have e3 : ∀ k : ℂ, (ENNReal.ofReal (‖m k‖ ^ 2)).toReal • ‖((F.eval (‖k‖ ^ 2) : ℝ) : ℂ)‖ ^ 2 = ‖m k‖ ^ 2 * (F.eval (‖k‖ ^ 2)) ^ 2 := by
    intro k
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integrable_withDensity_iff_integrable_smul₀' hmm (Eventually.of_forall fun k => ENNReal.ofReal_lt_top)] at h3
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmm (Eventually.of_forall fun k => ENNReal.ofReal_lt_top)]
  simp only [e3] at h3 ⊢
  exact ⟨h3, trivial⟩
end
end Dodecagonal
