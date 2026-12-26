import Dodecagonal.Sheet1
import Mathlib.Analysis.ODE.Gronwall

/-! # Products of two Helmholtz fields: the two sheets -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ContDiff

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}

/-- a bounded multiplier as a bounded operator -/
noncomputable def Tc (R : Rep X) {m : ℂ → ℂ} (h : Bmu m) : X →L[ℂ] X :=
  LinearMap.mkContinuous { toFun := fun f => R.sp f m, map_add' := R.sp_vadd h, map_smul' := R.sp_vsmul h } h.2.choose fun f => norm_sp_le h h.2.choose_spec f
lemma Tc_apply {m : ℂ → ℂ} (h : Bmu m) (f : X) : R.Tc h f = R.sp f m := rfl

lemma Bmu.exp {m : ℂ → ℂ} (h : Bmu m) (t : ℝ) : Bmu fun k => cexp (t * m k) := by
  obtain ⟨h1, B, hB⟩ := h
  refine ⟨(Complex.continuous_exp.measurable).comp (h1.const_mul _), Real.exp (|t| * B), fun k => ?_⟩
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)

lemma exp_hasDeriv0 {m : ℂ → ℂ} (h : Bmu m) (f : X) : HasDerivAt (fun t : ℝ => R.sp f fun k => cexp (t * m k)) (R.sp f m) 0 := by
  obtain ⟨B, hB⟩ := h.2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun t : ℝ => R.sp f (fun k => cexp (((0 + t : ℝ) : ℂ) * m k)) - R.sp f (fun k => cexp (((0 : ℝ) : ℂ) * m k)) - t • R.sp f m) =O[𝓝 0] fun t : ℝ => t ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (B ^ 2 * ‖f‖) ?_
    have : ∀ᶠ t : ℝ in 𝓝 0, |t| * B ≤ 1 := by
      have hc : Tendsto (fun t : ℝ => |t| * B) (𝓝 0) (𝓝 (|0| * B)) := (continuous_abs.mul continuous_const).tendsto 0
      rw [abs_zero, zero_mul] at hc
      exact hc.eventually (Iic_mem_nhds one_pos)
    filter_upwards [this] with t ht
    have b1 := h.exp t
    have b2 := (Bmu.const (t : ℂ)).mul h
    have e : R.sp f (fun k => cexp (((0 + t : ℝ) : ℂ) * m k)) - R.sp f (fun k => cexp (((0 : ℝ) : ℂ) * m k)) - t • R.sp f m = R.sp f fun k => cexp (t * m k) - 1 - t * m k := by
      rw [sp_msub (b1.sub (Bmu.const 1)) b2, sp_msub b1 (Bmu.const 1), sp_msmul h]
      simp
    rw [e]
    refine (norm_sp_le ((b1.sub (Bmu.const 1)).sub b2) (B := B ^ 2 * t ^ 2) (fun k => ?_) f).trans (le_of_eq ?_)
    · have h1 : ‖(t : ℂ) * m k‖ ≤ |t| * B := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
      refine (Complex.norm_exp_sub_one_sub_id_le (h1.trans ht)).trans ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_))
      rw [mul_pow, sq_abs, mul_comm]
    · rw [Real.norm_of_nonneg (by positivity)]; ring
  refine hO.trans_isLittleO ?_
  simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (show 1 < 2 by norm_num)

lemma exp_hasDeriv {m : ℂ → ℂ} (h : Bmu m) (f : X) (t : ℝ) :
    HasDerivAt (fun t : ℝ => R.sp f fun k => cexp (t * m k)) (R.sp (R.sp f fun k => cexp (t * m k)) m) t := by
  have h1 := exp_hasDeriv0 (R := R) h (R.sp f fun k => cexp (t * m k))
  have h2 : HasDerivAt (fun s : ℝ => R.sp (R.sp f fun k => cexp (t * m k)) fun k => cexp (((s - t : ℝ) : ℂ) * m k)) (R.sp (R.sp f fun k => cexp (t * m k)) m) t := by
    have h3 : HasDerivAt (fun s : ℝ => R.sp (R.sp f fun k => cexp (t * m k)) fun k => cexp ((s : ℂ) * m k)) (R.sp (R.sp f fun k => cexp (t * m k)) m) (t - t) := by rw [sub_self]; exact h1
    exact h3.comp_sub_const t t
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only
  rw [sp_mmul (h.exp t) (h.exp (s - t))]
  congr 1; funext k
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- the flow of a bounded multiplier -/
theorem flow {m : ℂ → ℂ} (h : Bmu m) {F : ℝ → X} (hF : ∀ t, HasDerivAt F (R.sp (F t) m) t) (t : ℝ) : F t = R.sp (F 0) fun k => cexp (t * m k) := by
  have h1 := ODE_solution_unique_univ (v := fun _ x => R.Tc h x) (s := fun _ => Set.univ) (K := ‖R.Tc h‖₊) (t₀ := 0) (f := F) (g := fun t : ℝ => R.sp (F 0) fun k => cexp (t * m k))
    (fun t => ((R.Tc h).lipschitz).lipschitzOnWith) (fun t => ⟨hF t, trivial⟩) (fun t => ⟨exp_hasDeriv h (F 0) t, trivial⟩) (by simp [R.sp_one])
  exact congrFun h1 t
end Rep
open Rep

/-- the square root of `w`, imaginary where `w < 0` -/
noncomputable def rt (ρ σ : ℝ) (k : ℂ) : ℂ := if 0 ≤ wr ρ σ k then ((√(wr ρ σ k) : ℝ) : ℂ) else I * ((√(-wr ρ σ k) : ℝ) : ℂ)
lemma rt_sq (ρ σ : ℝ) (k : ℂ) : rt ρ σ k ^ 2 = (wr ρ σ k : ℂ) := by
  unfold rt; split_ifs with h
  · rw [← ofReal_pow, Real.sq_sqrt h]
  · rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
lemma rt_norm_sq (ρ σ : ℝ) (k : ℂ) : ‖rt ρ σ k‖ ^ 2 = |wr ρ σ k| := by
  rw [← norm_pow, rt_sq, Complex.norm_real, Real.norm_eq_abs]
lemma rt_meas (ρ σ : ℝ) : Measurable (rt ρ σ) := by
  have h := (wr_cont ρ σ).measurable
  unfold rt
  exact Measurable.ite (measurableSet_le measurable_const h) (Complex.measurable_ofReal.comp h.sqrt) ((Complex.measurable_ofReal.comp h.neg.sqrt).const_mul I)

/-- the first wave vector on the sheet `ε`, as the symbol of a derivative: `i k_v = (α s_v + ε √w s'_v)/|s|²` -/
noncomputable def KK (ρ σ : ℝ) (ε v k : ℂ) : ℂ := (al ρ σ k * dsym v k + ε * rsym v k * rt ρ σ k) / ((‖k‖ ^ 2 : ℝ) : ℂ)

/-- admissible sets of frequencies -/
structure ShAdm (ρ σ : ℝ) (A : Set ℂ) : Prop where
  meas : MeasurableSet A
  bdd : ∃ r : ℝ, ∀ k ∈ A, ‖k‖ ≤ r
  ne : ∀ k ∈ A, k ≠ 0
  kb : ∀ v : ℂ, ∃ B : ℝ, ∀ k ∈ A, ‖al ρ σ k * dsym v k / ((‖k‖ ^ 2 : ℝ) : ℂ)‖ ≤ B ∧ ‖rsym v k * rt ρ σ k / ((‖k‖ ^ 2 : ℝ) : ℂ)‖ ≤ B

/-- indicator functions -/
noncomputable def ind (A : Set ℂ) (k : ℂ) : ℂ := A.indicator (fun _ => 1) k
lemma ind_sq (A : Set ℂ) (k : ℂ) : ind A k * ind A k = ind A k := by
  unfold ind; by_cases h : k ∈ A <;> simp [h]
lemma ind_ne {A : Set ℂ} {k : ℂ} (h : ind A k ≠ 0) : k ∈ A := by
  by_contra h'; exact h (by simp [ind, h'])

variable {ρ σ : ℝ} {A : Set ℂ} {ε : ℂ}
namespace ShAdm
variable (a : ShAdm ρ σ A)
include a

lemma loc : Loc (ind A) := by
  obtain ⟨r, hr⟩ := a.bdd
  refine ⟨measurable_const.indicator a.meas, ⟨1, fun k => ?_⟩, ⟨r, fun k hk => hr k (ind_ne hk)⟩⟩
  unfold ind; by_cases h : k ∈ A <;> simp [h]
lemma locr : Loc fun k => ind A k * rt ρ σ k := by
  obtain ⟨B, hB⟩ := (a.loc.mul (g := fun k => (wr ρ σ k : ℂ)) (Complex.continuous_ofReal.comp (wr_cont ρ σ))).bd
  obtain ⟨r, hr⟩ := a.bdd
  refine ⟨a.loc.meas.mul (rt_meas ρ σ), ⟨√B, fun k => ?_⟩, ⟨r, fun k hk => hr k (ind_ne (left_ne_zero_of_mul hk))⟩⟩
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := hB k
  rw [← ind_sq A k, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← rt_norm_sq] at h1
  rw [norm_mul]; nlinarith
lemma kbmu (hε : ‖ε‖ ≤ 1) (v : ℂ) : Rep.Bmu fun k => ind A k * KK ρ σ ε v k := by
  obtain ⟨B, hB⟩ := a.kb v
  refine ⟨a.loc.meas.mul ?_, 2 * |B|, fun k => ?_⟩
  · unfold KK
    have m1 : Measurable fun k : ℂ => ((‖k‖ ^ 2 : ℝ) : ℂ) := (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
    have m2 : Measurable fun k : ℂ => al ρ σ k * dsym v k := ((al_cont ρ σ).mul (dsym_cont v)).measurable
    have m3 : Measurable fun k : ℂ => ε * rsym v k * rt ρ σ k := ((rsym_cont v).measurable.const_mul ε).mul (rt_meas ρ σ)
    exact (m2.add m3).div m1
  · by_cases h : k ∈ A
    · have h1 := hB k h
      have e : ind A k * KK ρ σ ε v k = al ρ σ k * dsym v k / ((‖k‖ ^ 2 : ℝ) : ℂ) + ε * (rsym v k * rt ρ σ k / ((‖k‖ ^ 2 : ℝ) : ℂ)) := by
        simp only [ind, h, Set.indicator_of_mem, KK]; ring
      show ‖ind A k * KK ρ σ ε v k‖ ≤ _
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h2 : ‖ε‖ * ‖rsym v k * rt ρ σ k / ((‖k‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 * B := mul_le_mul hε h1.2 (norm_nonneg _) zero_le_one
      linarith [le_abs_self B, h1.1]
    · simp only [ind, h, not_false_eq_true, Set.indicator_of_notMem, zero_mul, norm_zero]; positivity
end ShAdm

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {b c : Lp ℂ 4 P}

/-- the part of the product on the sheet `ε`, times `2√w` -/
noncomputable def Ys (ρ σ : ℝ) (A : Set ℂ) (ε : ℂ) (b c : Lp ℂ 4 P) : Lp ℂ 2 P :=
  (R2 P).sp (mul4 P b c) (fun k => ind A k * rt ρ σ k) - ε • (R2 P).sp (Jj b c) (ind A)

/-- a vector killed by a nonvanishing multiplier vanishes -/
lemma sp_cancel {f : Lp ℂ 2 P} {n e : ℂ → ℂ} (hn : Bmu n) (he : Bmu e) (h0 : (R2 P).sp f n = 0) (h1 : (R2 P).sp f e = f) (h : ∀ k, e k ≠ 0 → n k ≠ 0) : f = 0 := by
  have h2 := ae_of_sp_zero (hn.memLp _) h0
  rw [← h1, (R2 P).sp_congr (m' := fun _ => 0 * 1) (he.memLp _) (by filter_upwards [h2] with k hk; by_contra h3; exact h k (by simpa using h3) hk),
    sp_msmul (Bmu.const 1), zero_smul]

theorem Ys_left (a : ShAdm ρ σ A) (hε : ε ^ 2 = 1) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) (v : ℂ) :
    Ys ρ σ A ε ((R4 P).D v b) c = (R2 P).sp (Ys ρ σ A ε b c) fun k => ind A k * KK ρ σ ε v k := by
  have hε1 : ‖ε‖ ≤ 1 := by
    have : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
    nlinarith [norm_nonneg ε]
  have l1 := a.loc
  have l2 := a.locr
  have b3 := a.kbmu hε1 v
  have hq : Continuous fun k : ℂ => ((‖k‖ ^ 2 : ℝ) : ℂ) := by fun_prop
  have b4 := l1.mul hq
  have e1 : ∀ k, ind A k * rt ρ σ k * ind A k = ind A k * rt ρ σ k := fun k => by linear_combination rt ρ σ k * ind_sq A k
  rw [← sub_eq_zero]
  refine sp_cancel (n := fun k => ind A k * ((‖k‖ ^ 2 : ℝ) : ℂ)) (e := ind A) b4.bmu l1.bmu ?_ ?_ fun k hk => mul_ne_zero hk ?_
  · rw [sp_vsub b4.bmu, sp_mmul b3 b4.bmu, Ys, Ys, sp_vsub b4.bmu, sp_vsmul _ b4.bmu, sp_mmul l2.bmu b4.bmu, sp_mmul l1.bmu b4.bmu]
    have f1 : (fun k => ind A k * ((‖k‖ ^ 2 : ℝ) : ℂ) * (ind A k * rt ρ σ k)) = fun k => ind A k * rt ρ σ k * ((‖k‖ ^ 2 : ℝ) : ℂ) := by
      funext k; linear_combination ((‖k‖ ^ 2 : ℝ) : ℂ) * rt ρ σ k * ind_sq A k
    have f2 : (fun k => ind A k * ((‖k‖ ^ 2 : ℝ) : ℂ) * ind A k) = fun k => ind A k * ((‖k‖ ^ 2 : ℝ) : ℂ) := by
      funext k; linear_combination ((‖k‖ ^ 2 : ℝ) : ℂ) * ind_sq A k
    have m1 := ((l1.mul (al_cont ρ σ)).mul (dsym_cont v)).bmu
    have m2 := (l1.mul (rsym_cont v)).bmu
    have m3 : Bmu fun k => ind A k * rt ρ σ k * rsym v k := (l2.mul (rsym_cont v)).bmu
    have m4 : Bmu fun k => ind A k * rt ρ σ k * al ρ σ k * dsym v k := ((l2.mul (al_cont ρ σ)).mul (dsym_cont v)).bmu
    have m5 : Bmu fun k => ind A k * rsym v k * (wr ρ σ k : ℂ) := ((l1.mul (rsym_cont v)).mul (Complex.continuous_ofReal.comp (wr_cont ρ σ))).bmu
    have f3 : (fun k => ind A k * ((‖k‖ ^ 2 : ℝ) : ℂ) * (ind A k * KK ρ σ ε v k)) = fun k => ind A k * al ρ σ k * dsym v k + ε * (ind A k * rt ρ σ k * rsym v k) := by
      funext k
      by_cases h : k ∈ A
      · have : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 (a.ne k h))
        simp only [ind, h, Set.indicator_of_mem, KK]; field_simp
      · simp [ind, h]
    have b5 := m1.add ((Bmu.const ε).mul m3)
    rw [f1, f2, f3, sp_left l2 hb hc v, sp_leftJ l1 hb hc v, sp_vsub b5, sp_vsmul _ b5, sp_mmul l2.bmu b5, sp_mmul l1.bmu b5]
    have g1 : (fun k => (ind A k * al ρ σ k * dsym v k + ε * (ind A k * rt ρ σ k * rsym v k)) * (ind A k * rt ρ σ k))
        = fun k => ind A k * rt ρ σ k * al ρ σ k * dsym v k + ε * (ind A k * rsym v k * (wr ρ σ k : ℂ)) := by
      funext k
      have h1 := ind_sq A k
      have h2 := rt_sq ρ σ k
      linear_combination (al ρ σ k * dsym v k * rt ρ σ k + ε * rt ρ σ k ^ 2 * rsym v k) * h1 + ε * ind A k * rsym v k * h2
    have g2 : (fun k => (ind A k * al ρ σ k * dsym v k + ε * (ind A k * rt ρ σ k * rsym v k)) * ind A k)
        = fun k => ind A k * al ρ σ k * dsym v k + ε * (ind A k * rt ρ σ k * rsym v k) := by
      funext k
      linear_combination (al ρ σ k * dsym v k + ε * rt ρ σ k * rsym v k) * ind_sq A k
    rw [g1, g2, sp_madd m4 ((Bmu.const ε).mul m5), sp_madd m1 ((Bmu.const ε).mul m3), sp_msmul m5, sp_msmul m3]
    have : ε * ε = 1 := by rw [← sq]; exact hε
    simp only [smul_sub, smul_add, smul_smul, this, one_smul]
    abel
  · rw [sp_vsub l1.bmu, Ys, Ys, sp_vsub l1.bmu, sp_vsmul _ l1.bmu, sp_mmul l2.bmu l1.bmu, sp_mmul l1.bmu l1.bmu, sp_mmul b3 l1.bmu]
    congr 1
    · congr 2
      · funext k; linear_combination e1 k
      · congr 1; funext k; exact ind_sq A k
    · congr 1; funext k; linear_combination KK ρ σ ε v k * ind_sq A k
  · exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 (a.ne k (ind_ne hk)))
end Dodecagonal
