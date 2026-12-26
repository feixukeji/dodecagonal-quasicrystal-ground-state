import Dodecagonal.Paper81Field

/-! # Approximation of `L⁴` fields by smooth bounded fields -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap ENNReal InnerProductSpace
open Rep

namespace P81

lemma bil_tendsto {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] (M : E →L[ℂ] F →L[ℂ] G)
    {f : ℕ → E} {g : ℕ → F} {f' : E} {g' : F} (h : Tendsto f atTop (𝓝 f')) (h' : Tendsto g atTop (𝓝 g')) : Tendsto (fun n => M (f n) (g n)) atTop (𝓝 (M f' g')) := by
  exact (M.isBoundedBilinearMap.continuous.tendsto (f', g')).comp (h.prodMk_nhds h')

section vec
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}
lemma rs_tendsto {a : ℂ → ℝ} (ha : Bmr a) {f : ℕ → X} {g : X} (h : Tendsto f atTop (𝓝 g)) : Tendsto (fun n => R.rs (f n) a) atTop (𝓝 (R.rs g a)) := by
  obtain ⟨hm, C, hC⟩ := id ha
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have bnd : ∀ x : X, ‖R.rs x a‖ ≤ C * ‖x‖ := fun x => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [rs, R.norm_sp_sq (ha.bmu.memLp _), mul_pow, ← R.spec_univ]
    have h1 : ∀ k : ℂ, ‖((a k : ℝ) : ℂ)‖ ^ 2 ≤ C ^ 2 := fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC k) 2
    refine (integral_mono_of_nonneg (Eventually.of_forall fun k => sq_nonneg _) (integrable_const (C ^ 2)) (Eventually.of_forall h1)).trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_comm]
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  have h2 := h.const_mul C
  rw [mul_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h2
  have e : R.rs (f n) a - R.rs g a = R.rs (f n - g) a := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (R.rs g a), ← R.rs_vsmul ha, ← R.rs_vadd ha]; congr 1; module
  rw [e]; exact bnd _
lemma con_lim {s : Set ℂ} (hs : MeasurableSet s) {f : ℕ → X} {g : X} (h : Tendsto f atTop (𝓝 g)) (hf : ∀ n, R.Con (f n) s) : R.Con g s := by
  rw [con_iff hs]
  have h1 := rs_tendsto (R := R) (ind_bmr hs.compl) h
  have h2 : (fun n => R.rs (f n) (sᶜ.indicator fun _ => 1)) = fun _ => 0 := funext fun n => (con_iff hs).1 (hf n)
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds
lemma mult_tendsto {h : ℝ → ℝ} (lh : Lb h) {f : ℕ → X} {g : X} (hf : Tendsto f atTop (𝓝 g)) (hc : ∀ n, R.Con (f n) Bal) : Tendsto (fun n => mult R h (f n)) atTop (𝓝 (mult R h g)) := by
  rw [mult_bd lh (con_lim mBal hf hc) subset_rfl]
  simp only [fun n => mult_bd lh (hc n) subset_rfl]
  exact rs_tendsto lh.bmr hf
lemma SigV_tendsto {D : Data} (t : ℝ) {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) {X1 Xq : ℝ → Fin 3 → ℝ} (l1 : ∀ i, Lb fun τ => X1 τ i) (lq : ∀ i, Lb fun τ => Xq τ i)
    {u v J : ℕ → X} {B : ℕ → Fin 3 → X} {Z : ℕ → ℕ → Fin 2 → X} {u' v' J' : X} {B' : Fin 3 → X} {Z' : ℕ → Fin 2 → X}
    (hu : Tendsto u atTop (𝓝 u')) (hv : Tendsto v atTop (𝓝 v')) (hJ : Tendsto J atTop (𝓝 J')) (hB : ∀ i, Tendsto (fun n => B n i) atTop (𝓝 (B' i))) (hZ : ∀ m ∈ D.evn, ∀ i, Tendsto (fun n => Z n m i) atTop (𝓝 (Z' m i)))
    (cB : ∀ n i, R.Con (B n i) Bal) (cJ : ∀ n, R.Con (J n) Bal) :
    Tendsto (fun n => SigV R D t χ₀ X1 Xq (u n) (v n) (B n) (J n) (Z n)) atTop (𝓝 (SigV R D t χ₀ X1 Xq u' v' B' J' Z')) := by
  have re : ∀ {f g : ℕ → X} {f' g' : X}, Tendsto f atTop (𝓝 f') → Tendsto g atTop (𝓝 g') → Tendsto (fun n => (⟪f n, g n⟫_ℂ).re) atTop (𝓝 (⟪f', g'⟫_ℂ).re) := fun h1 h2 =>
    (Complex.continuous_re.tendsto _).comp (h1.inner h2)
  have sq : ∀ {f : ℕ → X} {f' : X}, Tendsto f atTop (𝓝 f') → Tendsto (fun n => ‖f n‖ ^ 2) atTop (𝓝 (‖f'‖ ^ 2)) := fun h => h.norm.pow 2
  refine Tendsto.add (Tendsto.add (Tendsto.add (Tendsto.add (Tendsto.add ?_ ?_) ?_) ?_) ?_) ?_
  · exact tendsto_const_nhds.add ((((sq hu).const_mul _).add ((sq hv).const_mul _)).const_mul 2)
  · exact ((sq hu).const_mul _).add ((tendsto_finsetSum _ fun i _ => re hu (mult_tendsto (l1 i) (hB i) fun n => cB n i)).const_mul 2)
  · exact ((sq hv).const_mul _).add ((tendsto_finsetSum _ fun i _ => re hv (mult_tendsto (lq i) (hB i) fun n => cB n i)).const_mul 2)
  · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => re (hB i) (mult_tendsto (lb_Gt hχ i j) (hB j) fun n => cB n j)
  · exact (re hJ (mult_tendsto (Lb.of_cont D.δ.continuous) hJ cJ)).const_mul 4
  · exact tendsto_finsetSum _ fun m hm => tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (re (hZ m hm i) (hZ m hm j)).const_mul _
end vec

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- averages with a Schwartz kernel -/
noncomputable def oP (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (κ : 𝓢(ℂ, ℂ)) (ψ : Lp ℂ 4 P) : Lp ℂ 4 P := (R4 P).op volume κ ψ
lemma oP_tendsto (κ : 𝓢(ℂ, ℂ)) {f : ℕ → Lp ℂ 4 P} {g : Lp ℂ 4 P} (h : Tendsto f atTop (𝓝 g)) : Tendsto (fun n => oP P κ (f n)) atTop (𝓝 (oP P κ g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  have h2 := h.const_mul (∫ y, ‖κ y‖)
  rw [mul_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h2
  rw [oP, oP, ← (R4 P).op_sub κ.integrable]; exact (R4 P).op_norm_le _ _
lemma oP_D (κ : 𝓢(ℂ, ℂ)) (v : ℂ) (ψ : Lp ℂ 4 P) : (R4 P).D v (oP P κ ψ) = oP P (dk v κ) ψ := (R4 P).D_op κ ψ v
lemma oP_comb (κ κ' : 𝓢(ℂ, ℂ)) (c d : ℂ) (ψ : Lp ℂ 4 P) : oP P (c • κ + d • κ') ψ = c • oP P κ ψ + d • oP P κ' ψ := by
  rw [oP, oP, oP, ← (R4 P).op_weight_smul, ← (R4 P).op_weight_smul, ← (R4 P).op_weight_add (κ.integrable.const_mul c) (κ'.integrable.const_mul d)]; rfl
lemma oP_dC (κ : 𝓢(ℂ, ℂ)) (ψ : Lp ℂ 4 P) : dC P (oP P κ ψ) = oP P ((-I) • dk 1 κ + (1 : ℂ) • dk I κ) ψ := by
  rw [dC, oP_D, oP_D, oP_comb]
lemma oP_iter (κ : 𝓢(ℂ, ℂ)) (n : ℕ) : ∃ κ' : 𝓢(ℂ, ℂ), ∀ ψ : Lp ℂ 4 P, (dC P)^[n] (oP P κ ψ) = oP P κ' ψ := by
  induction n with
  | zero => exact ⟨κ, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨κ', h⟩ := ih
    exact ⟨_, fun ψ => by rw [Function.iterate_succ_apply', h, oP_dC]⟩
lemma mul4_tendsto {f g : ℕ → Lp ℂ 4 P} {f' g' : Lp ℂ 4 P} (h : Tendsto f atTop (𝓝 f')) (h' : Tendsto g atTop (𝓝 g')) : Tendsto (fun n => mul4 P (f n) (g n)) atTop (𝓝 (mul4 P f' g')) :=
  bil_tendsto (mul4 P) h h'
lemma incl_oP (κ : 𝓢(ℂ, ℂ)) (ψ : Lp ℂ 4 P) : incl P (oP P κ ψ) = (R2 P).op volume κ (incl P ψ) := by
  refine ((incl P).integral_comp_comm ((R4 P).op_integrable κ.integrable ψ)).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change incl P (κ y • (R4 P).U y ψ) = κ y • (R2 P).U y (incl P ψ)
  rw [map_smul, incl_equiv]
lemma ls_oP (κ : 𝓢(ℂ, ℂ)) {φ : Ω → ℂ} {B : ℝ} (hB : Bm B φ) {g : Lp ℂ 4 P} (hg : g =ᵐ[P] φ) : LS (oP P κ g) (cvs κ hB) :=
  LS.of_incl ((R4 P).op_smooth κ g) (by rw [incl_oP, cl_cv' κ hB ((incl_coe g).trans hg)])

/-- real `L⁴` fields are limits of bounded ones -/
lemma approx {ψ : Lp ℂ 4 P} (hψ : star ψ = ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : Ω → ℂ) (B : ℝ) (g : Lp ℂ 4 P), Bm B φ ∧ (∀ ω, (starRingEnd ℂ) (φ ω) = φ ω) ∧ g =ᵐ[P] φ ∧ (∀ᵐ ω ∂P, ‖φ ω‖ ≤ ‖ψ ω‖) ∧ ‖g - ψ‖ ≤ ε := by
  have hm := (Lp.stronglyMeasurable ψ).measurable
  set f : Ω → ℂ := fun ω => ((ψ ω).re : ℂ) with hf
  have fm : Measurable f := Complex.measurable_ofReal.comp (Complex.measurable_re.comp hm)
  have fe : f =ᵐ[P] ψ := by
    filter_upwards [star_coe ψ] with ω h1
    rw [hψ] at h1
    exact (Complex.conj_eq_iff_re.1 h1.symm)
  have f4 : MemLp f 4 P := (memLp_congr_ae fe).2 (Lp.memLp ψ)
  obtain ⟨M, hM⟩ := f4.eLpNorm_indicator_norm_ge_le (ε := ENNReal.ofReal ε) (by simpa using hε)
  set s : Set Ω := {x | M ≤ ‖f x‖₊} with hs
  have sm : MeasurableSet s := measurableSet_le measurable_const (measurable_coe_nnreal_real.comp fm.nnnorm)
  have p4 : MemLp (sᶜ.indicator f) 4 P := f4.indicator sm.compl.nullMeasurableSet
  have le1 : ∀ ω, ‖sᶜ.indicator f ω‖ ≤ ‖f ω‖ := fun ω => norm_indicator_le_norm_self _ _
  refine ⟨sᶜ.indicator f, |M|, p4.toLp _, ⟨fm.indicator sm.compl, fun ω => ?_⟩, fun ω => ?_, p4.coeFn_toLp, ?_, ?_⟩
  · by_cases h : ω ∈ sᶜ
    · rw [indicator_of_mem h]
      have : ¬ (M ≤ ‖f ω‖₊) := h
      exact (not_le.1 this).le.trans (le_abs_self M)
    · rw [indicator_of_notMem h, norm_zero]; exact abs_nonneg _
  · by_cases h : ω ∈ sᶜ
    · rw [indicator_of_mem h]; exact conj_ofReal _
    · rw [indicator_of_notMem h, map_zero]
  · filter_upwards [fe] with ω h; rw [← h]; exact le1 ω
  · rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans (le_of_eq ?_) hM)
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (p4.toLp _) ψ, p4.coeFn_toLp, fe] with ω h1 h2 h3
    rw [Pi.neg_apply, h1, Pi.sub_apply, h2, ← h3]
    by_cases h : ω ∈ s
    · rw [indicator_of_mem h, indicator_of_notMem (notMem_compl_iff.2 h)]; simp
    · rw [indicator_of_notMem h, indicator_of_mem (show ω ∈ sᶜ from h)]; simp

/-- the approximating sequence -/
structure Seq (ψ : Lp ℂ 4 P) (g : ℕ → Lp ℂ 4 P) (a b : ℕ → smAlg Ω) : Prop where
  lim : Tendsto g atTop (𝓝 ψ)
  n2 : ∀ n, Near2 (a n) (b n)
  la : ∀ n, LS (oP P zet1.kr (g n)) (a n)
  lb : ∀ n, LS (oP P zetr.kr (g n)) (b n)
  est : ∀ n (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → eLpNorm (ψ : Ω → ℂ) p P ≠ ∞ →
    np P p (a n) ≤ (∫⁻ y, ‖zet1.kr y‖ₑ).toReal * (eLpNorm (ψ : Ω → ℂ) p P).toReal ∧ np P p (b n) ≤ (∫⁻ y, ‖zetr.kr y‖ₑ).toReal * (eLpNorm (ψ : Ω → ℂ) p P).toReal

theorem exists_seq {ψ : Lp ℂ 4 P} (hψ : star ψ = ψ) : ∃ g a b, Seq ψ g a b := by
  have h := fun n : ℕ => approx hψ (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose φ B g hB hr hg hle hn using h
  refine ⟨g, fun n => ua (hB n), fun n => ub (hB n), ?_, fun n => near2 (hB n) (hr n), fun n => ls_oP _ (hB n) (hg n), fun n => ls_oP _ (hB n) (hg n), fun n p h1 ht hp => ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hn tendsto_one_div_add_atTop_nhds_zero_nat
  · have key : ∀ κ : 𝓢(ℂ, ℂ), np P p (cvs κ (hB n)) ≤ (∫⁻ y, ‖κ y‖ₑ).toReal * (eLpNorm (ψ : Ω → ℂ) p P).toReal := fun κ => by
      rw [← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top (kk_ne κ) hp) ?_
      refine (eLpNorm_cv_le κ (hB n).1 h1 ht).trans (mul_le_mul_right ?_ _)
      exact eLpNorm_mono_ae (hB n).1.aestronglyMeasurable (hle n)
    exact ⟨key _, key _⟩
end
end P81
end Dodecagonal
