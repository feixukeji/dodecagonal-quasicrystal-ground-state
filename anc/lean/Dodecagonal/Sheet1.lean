import Dodecagonal.Dens
import Dodecagonal.SpLimit
import Dodecagonal.Triads

/-! # Products of two Helmholtz fields: differential identities

For Helmholtz fields `b, c` (radii `ρ, σ`) the products `M b c` and their derivatives are related by multipliers in `s = k + l`. -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ContDiff

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}

lemma norm_sp_le {m : ℂ → ℂ} (h : Bmu m) {B : ℝ} (hB : ∀ k, ‖m k‖ ≤ B) (f : X) : ‖R.sp f m‖ ≤ B * ‖f‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [R.norm_sp_sq (h.memLp _), mul_pow, ← spec_univ]
  calc _ ≤ ∫ _, B ^ 2 ∂(R.spec f) := integral_mono_of_nonneg (Eventually.of_forall fun k => by positivity) (integrable_const _)
        (Eventually.of_forall fun k => pow_le_pow_left₀ (norm_nonneg _) (hB k) 2)
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
lemma Bmu.add {m n : ℂ → ℂ} (h : Bmu m) (h' : Bmu n) : Bmu fun k => m k + n k := by
  obtain ⟨h1, B, hB⟩ := h
  obtain ⟨h2, C, hC⟩ := h'
  exact ⟨h1.add h2, B + C, fun k => (norm_add_le _ _).trans (add_le_add (hB k) (hC k))⟩
lemma Bmu.const (c : ℂ) : Bmu fun _ => c := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩
lemma Bmu.neg {m : ℂ → ℂ} (h : Bmu m) : Bmu fun k => -m k := by
  obtain ⟨h1, B, hB⟩ := h
  exact ⟨h1.neg, B, fun k => by rw [norm_neg]; exact hB k⟩
lemma Bmu.sub {m n : ℂ → ℂ} (h : Bmu m) (h' : Bmu n) : Bmu fun k => m k - n k := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
lemma sp_madd {m n : ℂ → ℂ} (h : Bmu m) (h' : Bmu n) (f : X) : R.sp f (fun k => m k + n k) = R.sp f m + R.sp f n := R.sp_add (h.memLp _) (h'.memLp _)
lemma sp_msub {m n : ℂ → ℂ} (h : Bmu m) (h' : Bmu n) (f : X) : R.sp f (fun k => m k - n k) = R.sp f m - R.sp f n := R.sp_sub (h.memLp _) (h'.memLp _)
lemma sp_msmul {m : ℂ → ℂ} (h : Bmu m) (c : ℂ) (f : X) : R.sp f (fun k => c * m k) = c • R.sp f m := R.sp_smul (h.memLp _) c
lemma sp_mmul {m n : ℂ → ℂ} (h : Bmu m) (h' : Bmu n) (f : X) : R.sp (R.sp f m) n = R.sp f fun k => n k * m k := R.sp_sp (h.memLp _) h'
lemma sp_vsub {m : ℂ → ℂ} (h : Bmu m) (f g : X) : R.sp (f - g) m = R.sp f m - R.sp g m := by
  rw [sub_eq_add_neg, R.sp_vadd h, ← neg_one_smul ℂ g, R.sp_vsmul h, neg_one_smul, ← sub_eq_add_neg]
lemma sp_vzero {m : ℂ → ℂ} (h : Bmu m) : R.sp (0 : X) m = 0 := by
  have := R.sp_vsmul h 0 (0 : X); rwa [zero_smul, zero_smul] at this

/-- a multiplier annihilating a vector vanishes almost everywhere -/
lemma ae_of_sp_zero {m : ℂ → ℂ} {f : X} (h : MemLp m 2 (R.spec f)) (h0 : R.sp f m = 0) : ∀ᵐ k ∂(R.spec f), m k = 0 := by
  have h1 := R.norm_sp_sq h
  rw [h0, norm_zero, zero_pow two_ne_zero] at h1
  have h2 := (integral_eq_zero_iff_of_nonneg (fun k => by positivity) (h.integrable_norm_pow (by norm_num))).1 h1.symm
  filter_upwards [h2] with k hk
  simpa using hk

end Rep

/-- bounded measurable multipliers with bounded support -/
structure Loc (h : ℂ → ℂ) : Prop where
  meas : Measurable h
  bd : ∃ B : ℝ, ∀ k, ‖h k‖ ≤ B
  supp : ∃ r : ℝ, ∀ k, h k ≠ 0 → ‖k‖ ≤ r
lemma Loc.bmu {h : ℂ → ℂ} (H : Loc h) : Rep.Bmu h := ⟨H.meas, H.bd⟩
lemma Loc.mul {h g : ℂ → ℂ} (H : Loc h) (hg : Continuous g) : Loc fun k => h k * g k := by
  obtain ⟨B, hB⟩ := H.bd
  obtain ⟨r, hr⟩ := H.supp
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨H.meas.mul hg.measurable, ⟨B * |C|, fun k => ?_⟩, ⟨r, fun k hk => hr k (left_ne_zero_of_mul hk)⟩⟩
  by_cases h0 : h k = 0
  · rw [h0, zero_mul, norm_zero]; exact mul_nonneg ((norm_nonneg _).trans (hB 0)) (abs_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul (hB k) ((hC k (by simpa using hr k h0)).trans (le_abs_self _)) (norm_nonneg _) ((norm_nonneg _).trans (hB 0))

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {b c : Lp ℂ 4 P} {ρ σ : ℝ} {h : ℂ → ℂ}
open Rep

lemma prod_hasD (hb : (R4 P).Smooth b) (hc : (R4 P).Smooth c) (v : ℂ) :
    (R2 P).HasD v (mul4 P b c) (mul4 P ((R4 P).D v b) c + mul4 P b ((R4 P).D v c)) := by
  have h1 := hb.hasDerivAt v 0
  have h2 := hc.hasDerivAt v 0
  have h3 : HasDerivAt (fun t : ℝ => mul4 P ((R4 P).U (t • v) b)) (mul4 P ((R4 P).U ((0:ℝ) • v) ((R4 P).D v b))) 0 :=
    ((mul4 P).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h4 : HasDerivAt (fun t : ℝ => (mul4 P ((R4 P).U (t • v) b)).restrictScalars ℝ) ((mul4 P ((R4 P).U ((0:ℝ) • v) ((R4 P).D v b))).restrictScalars ℝ) 0 :=
    (ContinuousLinearMap.restrictScalarsL ℂ (Lp ℂ 4 P) (Lp ℂ 2 P) ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  have h5 := h4.clm_apply h2
  simp only [zero_smul, (R4 P).zero'] at h5
  refine h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact mul4_equiv _ _ _

/-- the symbol of the derivative acts on products by the product rule -/
lemma sp_prod (H : Loc h) (hb : (R4 P).Smooth b) (hc : (R4 P).Smooth c) (v : ℂ) :
    (R2 P).sp (mul4 P b c) (fun k => h k * dsym v k) = (R2 P).sp (mul4 P ((R4 P).D v b) c) h + (R2 P).sp (mul4 P b ((R4 P).D v c)) h := by
  have h1 := prod_hasD hb hc v
  have h2 : (R2 P).HasD v ((R2 P).sp (mul4 P b c) fun _ => 1) (mul4 P ((R4 P).D v b) c + mul4 P b ((R4 P).D v c)) := by
    rw [(R2 P).sp_one]; exact h1
  obtain ⟨m1, e1⟩ := Rep.HasD.sp (R2 P) (memLp_const 1) h2
  simp only [mul_one] at m1 e1
  rw [← sp_vadd _ H.bmu, e1, sp_sp _ m1 H.bmu]

/-- `N(b,c) = ∂₁b ∂₁c + ∂₂b ∂₂c` -/
noncomputable def NnS (b c : Lp ℂ 4 P) : Lp ℂ 2 P := mul4 P ((R4 P).D 1 b) ((R4 P).D 1 c) + mul4 P ((R4 P).D I b) ((R4 P).D I c)
/-- `J(b,c) = ∂₁b ∂₂c - ∂₂b ∂₁c` -/
noncomputable def Jj (b c : Lp ℂ 4 P) : Lp ℂ 2 P := mul4 P ((R4 P).D 1 b) ((R4 P).D I c) - mul4 P ((R4 P).D I b) ((R4 P).D 1 c)

lemma dsym_sq (k : ℂ) : dsym 1 k * dsym 1 k + dsym I k * dsym I k = -((‖k‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [dsym, Complex.inner]
  simp; ring_nf; simp; ring

lemma helm_two {b : Lp ℂ 4 P} (hb : (R4 P).Helm ρ b) : (R4 P).D I ((R4 P).D I b) = (-(ρ : ℂ) ^ 2) • b - (R4 P).D 1 ((R4 P).D 1 b) := by
  rw [← hb.eq]; abel

/-- `(ρ² + σ² - |s|²)/2` -/
noncomputable def nu (ρ σ : ℝ) (k : ℂ) : ℂ := ((ρ ^ 2 + σ ^ 2 - ‖k‖ ^ 2 : ℝ) : ℂ) / 2
lemma nu_cont (ρ σ : ℝ) : Continuous (nu ρ σ) := by unfold nu; fun_prop
lemma dsym_cont (v : ℂ) : Continuous (dsym v) := dsym_continuous v

theorem sp_N (H : Loc h) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) :
    (R2 P).sp (mul4 P b c) (fun k => h k * nu ρ σ k) = (R2 P).sp (NnS b c) h := by
  have hbs := hb.smooth
  have hcs := hc.smooth
  have e1 : ∀ v : ℂ, (R2 P).sp (mul4 P b c) (fun k => h k * dsym v k * dsym v k) = (R2 P).sp (mul4 P ((R4 P).D v ((R4 P).D v b)) c) h
      + (2 : ℂ) • (R2 P).sp (mul4 P ((R4 P).D v b) ((R4 P).D v c)) h + (R2 P).sp (mul4 P b ((R4 P).D v ((R4 P).D v c))) h := by
    intro v
    rw [sp_prod (H.mul (dsym_cont v)) hbs hcs, sp_prod H (hbs.D v) hcs, sp_prod H hbs (hcs.D v)]; module
  have e2 : (fun k => h k * nu ρ σ k) = fun k => (((ρ : ℂ) ^ 2 + (σ : ℂ) ^ 2) / 2) * h k + (1 / 2) * (h k * dsym 1 k * dsym 1 k + h k * dsym I k * dsym I k) := by
    funext k
    have := dsym_sq k
    rw [nu]; push_cast at this ⊢; linear_combination -(h k / 2) * this
  have b1 := H.bmu
  have b2 := ((H.mul (dsym_cont 1)).mul (dsym_cont 1)).bmu
  have b3 := ((H.mul (dsym_cont I)).mul (dsym_cont I)).bmu
  rw [e2, sp_madd ((Bmu.const _).mul b1) ((Bmu.const _).mul (b2.add b3)), sp_msmul b1, sp_msmul (b2.add b3), sp_madd b2 b3, e1, e1, NnS, sp_vadd _ b1,
    helm_two hb, helm_two hc]
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, sp_vsub b1, sp_vsmul _ b1]
  module

/-- `N N + J J = ρ²σ²` -/
lemma JJ_NN (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) :
    (Jj ((R4 P).D 1 b) ((R4 P).D I c) - Jj ((R4 P).D I b) ((R4 P).D 1 c)) + (NnS ((R4 P).D 1 b) ((R4 P).D 1 c) + NnS ((R4 P).D I b) ((R4 P).D I c))
      = ((ρ : ℂ) ^ 2 * (σ : ℂ) ^ 2) • mul4 P b c := by
  have hbs := hb.smooth
  have hcs := hc.smooth
  simp only [Jj, NnS, helm_two hb, helm_two hc, hbs.D_comm I 1, hcs.D_comm I 1, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply]
  module

/-- `w(s) = ρ²σ² - ((ρ² + σ² - |s|²)/2)²`, the square of `det(k,l)` -/
noncomputable def wr (ρ σ : ℝ) (k : ℂ) : ℝ := ρ ^ 2 * σ ^ 2 - ((ρ ^ 2 + σ ^ 2 - ‖k‖ ^ 2) / 2) ^ 2
lemma wr_cont (ρ σ : ℝ) : Continuous (wr ρ σ) := by unfold wr; fun_prop

theorem sp_JJ (H : Loc h) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) :
    (R2 P).sp (Jj ((R4 P).D 1 b) ((R4 P).D I c) - Jj ((R4 P).D I b) ((R4 P).D 1 c)) h = (R2 P).sp (mul4 P b c) (fun k => h k * (wr ρ σ k : ℂ)) := by
  have b1 := H.bmu
  have e := congrArg (fun f => (R2 P).sp f h) (JJ_NN hb hc)
  simp only [sp_vadd _ b1, sp_vsmul _ b1] at e
  have e1 : (R2 P).sp (NnS ((R4 P).D 1 b) ((R4 P).D 1 c)) h + (R2 P).sp (NnS ((R4 P).D I b) ((R4 P).D I c)) h = (R2 P).sp (mul4 P b c) fun k => h k * nu ρ σ k * nu ρ σ k := by
    rw [sp_N (H.mul (nu_cont ρ σ)) hb hc, show NnS b c = mul4 P ((R4 P).D 1 b) ((R4 P).D 1 c) + mul4 P ((R4 P).D I b) ((R4 P).D I c) from rfl, sp_vadd _ (H.mul (nu_cont ρ σ)).bmu, sp_N H (hb.D 1) (hc.D 1), sp_N H (hb.D I) (hc.D I)]
  have e2 : (fun k => h k * (wr ρ σ k : ℂ)) = fun k => ((ρ : ℂ) ^ 2 * (σ : ℂ) ^ 2) * h k - h k * nu ρ σ k * nu ρ σ k := by
    funext k; rw [wr, nu]; push_cast; ring
  rw [e2, sp_msub ((Bmu.const _).mul b1) ((H.mul (nu_cont ρ σ)).mul (nu_cont ρ σ)).bmu, sp_msmul b1, ← e, ← e1]
  abel

/-- `α(s) = (|s|² + ρ² - σ²)/2 = k·s` -/
noncomputable def al (ρ σ : ℝ) (k : ℂ) : ℂ := ((‖k‖ ^ 2 + ρ ^ 2 - σ ^ 2 : ℝ) : ℂ) / 2
lemma al_cont (ρ σ : ℝ) : Continuous (al ρ σ) := by unfold al; fun_prop
/-- the symbol of the rotated derivative: `i (s₂ v₁ - s₁ v₂)` -/
noncomputable def rsym (v k : ℂ) : ℂ := ((k.im * v.re - k.re * v.im : ℝ) : ℂ) * I
lemma rsym_cont (v : ℂ) : Continuous (rsym v) := by unfold rsym; fun_prop
lemma dsym_dec (v k : ℂ) : dsym v k = v.re * dsym 1 k + v.im * dsym I k := by
  simp only [dsym, Complex.inner]; simp; ring
lemma rsym_dec (v k : ℂ) : rsym v k = v.re * dsym I k - v.im * dsym 1 k := by
  simp only [dsym, rsym, Complex.inner]; simp; ring
lemma al_nu (ρ σ : ℝ) (k : ℂ) : al ρ σ k = (ρ : ℂ) ^ 2 - nu ρ σ k := by rw [al, nu]; push_cast; ring

lemma sp_J (H : Loc h) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) (v : ℂ) :
    (R2 P).sp (Jj b c) (fun k => h k * dsym v k) = (R2 P).sp (Jj ((R4 P).D v b) c) h + (R2 P).sp (Jj b ((R4 P).D v c)) h := by
  have hbs := hb.smooth
  have hcs := hc.smooth
  rw [Jj, Jj, Jj, sp_vsub (H.mul (dsym_cont v)).bmu, sp_vsub H.bmu, sp_vsub H.bmu, sp_prod H (hbs.D 1) (hcs.D I), sp_prod H (hbs.D I) (hcs.D 1),
    hbs.D_comm v 1, hbs.D_comm v I, hcs.D_comm v 1, hcs.D_comm v I]; abel

lemma sp_left1 (H : Loc h) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) :
    (R2 P).sp (mul4 P ((R4 P).D 1 b) c) (fun k => h k * ((‖k‖ ^ 2 : ℝ) : ℂ)) = (R2 P).sp (mul4 P b c) (fun k => h k * al ρ σ k * dsym 1 k) - (R2 P).sp (Jj b c) (fun k => h k * dsym I k) := by
  have hbs := hb.smooth
  have hcs := hc.smooth
  have b1 := H.bmu
  have bn := (H.mul (nu_cont ρ σ)).bmu
  have e1 : (fun k => h k * ((‖k‖ ^ 2 : ℝ) : ℂ)) = fun k => ((ρ : ℂ) ^ 2 + (σ : ℂ) ^ 2) * h k - 2 * (h k * nu ρ σ k) := by
    funext k; rw [nu]; push_cast; ring
  have e2 : (fun k => h k * al ρ σ k * dsym 1 k) = fun k => (ρ : ℂ) ^ 2 * (h k * dsym 1 k) - h k * nu ρ σ k * dsym 1 k := by
    funext k; rw [al_nu]; ring
  rw [e1, e2, sp_msub ((Bmu.const _).mul b1) ((Bmu.const _).mul bn), sp_msub ((Bmu.const _).mul (H.mul (dsym_cont 1)).bmu) ((H.mul (nu_cont ρ σ)).mul (dsym_cont 1)).bmu,
    sp_msmul b1, sp_msmul bn, sp_msmul (H.mul (dsym_cont 1)).bmu, sp_N H (hb.D 1) hc, sp_prod H hbs hcs, sp_prod (H.mul (nu_cont ρ σ)) hbs hcs,
    sp_N H (hb.D 1) hc, sp_N H hb (hc.D 1), sp_J H hb hc]
  simp only [Jj, NnS, helm_two hb, helm_two hc, hbs.D_comm I 1, hcs.D_comm I 1, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, sp_vsub b1, sp_vadd _ b1, sp_vsmul _ b1]
  module

lemma sp_left2 (H : Loc h) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) :
    (R2 P).sp (mul4 P ((R4 P).D I b) c) (fun k => h k * ((‖k‖ ^ 2 : ℝ) : ℂ)) = (R2 P).sp (mul4 P b c) (fun k => h k * al ρ σ k * dsym I k) + (R2 P).sp (Jj b c) (fun k => h k * dsym 1 k) := by
  have hbs := hb.smooth
  have hcs := hc.smooth
  have b1 := H.bmu
  have bn := (H.mul (nu_cont ρ σ)).bmu
  have e1 : (fun k => h k * ((‖k‖ ^ 2 : ℝ) : ℂ)) = fun k => ((ρ : ℂ) ^ 2 + (σ : ℂ) ^ 2) * h k - 2 * (h k * nu ρ σ k) := by
    funext k; rw [nu]; push_cast; ring
  have e2 : (fun k => h k * al ρ σ k * dsym I k) = fun k => (ρ : ℂ) ^ 2 * (h k * dsym I k) - h k * nu ρ σ k * dsym I k := by
    funext k; rw [al_nu]; ring
  rw [e1, e2, sp_msub ((Bmu.const _).mul b1) ((Bmu.const _).mul bn), sp_msub ((Bmu.const _).mul (H.mul (dsym_cont I)).bmu) ((H.mul (nu_cont ρ σ)).mul (dsym_cont I)).bmu,
    sp_msmul b1, sp_msmul bn, sp_msmul (H.mul (dsym_cont I)).bmu, sp_N H (hb.D I) hc, sp_prod H hbs hcs, sp_prod (H.mul (nu_cont ρ σ)) hbs hcs,
    sp_N H (hb.D I) hc, sp_N H hb (hc.D I), sp_J H hb hc]
  simp only [Jj, NnS, helm_two hb, helm_two hc, hbs.D_comm I 1, hcs.D_comm I 1, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, sp_vsub b1, sp_vadd _ b1, sp_vsmul _ b1]
  module

/-- **the left derivative of a product**: `|s|² k_v = α(s) s_v + det(k,s) s'_v` -/
theorem sp_left (H : Loc h) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) (v : ℂ) :
    (R2 P).sp (mul4 P ((R4 P).D v b) c) (fun k => h k * ((‖k‖ ^ 2 : ℝ) : ℂ)) = (R2 P).sp (mul4 P b c) (fun k => h k * al ρ σ k * dsym v k) - (R2 P).sp (Jj b c) (fun k => h k * rsym v k) := by
  have hn : Loc fun k => h k * ((‖k‖ ^ 2 : ℝ) : ℂ) := H.mul (by fun_prop)
  have ha := H.mul (al_cont ρ σ)
  have e1 : (fun k => h k * al ρ σ k * dsym v k) = fun k => (v.re : ℂ) * (h k * al ρ σ k * dsym 1 k) + v.im * (h k * al ρ σ k * dsym I k) := by
    funext k; rw [dsym_dec]; ring
  have e2 : (fun k => h k * rsym v k) = fun k => (v.re : ℂ) * (h k * dsym I k) - v.im * (h k * dsym 1 k) := by
    funext k; rw [rsym_dec]; ring
  have a1 := (ha.mul (dsym_cont 1)).bmu
  have a2 := (ha.mul (dsym_cont I)).bmu
  have a3 := (H.mul (dsym_cont 1)).bmu
  have a4 := (H.mul (dsym_cont I)).bmu
  rw [Rep.D_decomp v b, map_add, map_smul, map_smul, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, sp_vadd _ hn.bmu, sp_vsmul _ hn.bmu, sp_vsmul _ hn.bmu,
    sp_left1 H hb hc, sp_left2 H hb hc, e1, e2, sp_madd ((Bmu.const _).mul a1) ((Bmu.const _).mul a2), sp_msub ((Bmu.const _).mul a4) ((Bmu.const _).mul a3),
    sp_msmul a1, sp_msmul a2, sp_msmul a3, sp_msmul a4]
  module

theorem sp_leftJ (H : Loc h) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) (v : ℂ) :
    (R2 P).sp (Jj ((R4 P).D v b) c) (fun k => h k * ((‖k‖ ^ 2 : ℝ) : ℂ)) = (R2 P).sp (Jj b c) (fun k => h k * al ρ σ k * dsym v k) - (R2 P).sp (mul4 P b c) (fun k => h k * rsym v k * (wr ρ σ k : ℂ)) := by
  have hbs := hb.smooth
  have hn : Loc fun k => h k * ((‖k‖ ^ 2 : ℝ) : ℂ) := H.mul (by fun_prop)
  have ha := (H.mul (al_cont ρ σ)).mul (dsym_cont v)
  have hr := H.mul (rsym_cont v)
  rw [← sp_JJ hr hb hc, show Jj ((R4 P).D v b) c = mul4 P ((R4 P).D 1 ((R4 P).D v b)) ((R4 P).D I c) - mul4 P ((R4 P).D I ((R4 P).D v b)) ((R4 P).D 1 c) from rfl,
    show Jj b c = mul4 P ((R4 P).D 1 b) ((R4 P).D I c) - mul4 P ((R4 P).D I b) ((R4 P).D 1 c) from rfl, sp_vsub hn.bmu, sp_vsub ha.bmu, sp_vsub hr.bmu,
    hbs.D_comm 1 v, hbs.D_comm I v, sp_left H (hb.D 1) (hc.D I), sp_left H (hb.D I) (hc.D 1)]
  abel

end Dodecagonal
