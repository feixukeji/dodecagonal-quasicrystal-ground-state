import Dodecagonal.Sheet2

/-! # The translation law on the sheets, and the absence of spectrum outside the annulus -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ContDiff
open Rep

variable {ρ σ : ℝ} {A : Set ℂ} {ε : ℂ}
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {b c : Lp ℂ 4 P}

lemma eps_cases (h : ε ^ 2 = 1) : ε = 1 ∨ ε = -1 := by
  have : (ε - 1) * (ε + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · left; linear_combination h
  · right; linear_combination h
lemma eps_norm (h : ε ^ 2 = 1) : ‖ε‖ ≤ 1 := by
  rcases eps_cases h with h | h <;> simp [h]

lemma hd_mulL (hb : (R4 P).Smooth b) (c : Lp ℂ 4 P) (v : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => mul4 P ((R4 P).U (t • v) b) c) (mul4 P ((R4 P).U (t • v) ((R4 P).D v b)) c) t :=
  (((mul4 P).flip c).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hb.hasDerivAt v t)
lemma hd_mulR (hc : (R4 P).Smooth c) (b : Lp ℂ 4 P) (v : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => mul4 P b ((R4 P).U (t • v) c)) (mul4 P b ((R4 P).U (t • v) ((R4 P).D v c))) t :=
  ((mul4 P b).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hc.hasDerivAt v t)
lemma hd_sp {F : ℝ → Lp ℂ 2 P} {F' : Lp ℂ 2 P} {m : ℂ → ℂ} (h : Bmu m) {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun t => (R2 P).sp (F t) m) ((R2 P).sp F' m) t :=
  (((R2 P).Tc h).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hF
lemma hd_JL (hb : (R4 P).Smooth b) (c : Lp ℂ 4 P) (v : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Jj ((R4 P).U (t • v) b) c) (Jj ((R4 P).D v ((R4 P).U (t • v) b)) c) t := by
  have h := (hd_mulL (hb.D 1) ((R4 P).D I c) v t).sub (hd_mulL (hb.D I) ((R4 P).D 1 c) v t)
  have e : Jj ((R4 P).D v ((R4 P).U (t • v) b)) c = mul4 P ((R4 P).U (t • v) ((R4 P).D v ((R4 P).D 1 b))) ((R4 P).D I c) - mul4 P ((R4 P).U (t • v) ((R4 P).D v ((R4 P).D I b))) ((R4 P).D 1 c) := by
    rw [Jj, hb.D_U, (hb.D v).D_U, (hb.D v).D_U, hb.D_comm 1 v, hb.D_comm I v]
  rw [e]
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Jj, hb.D_U]; rfl
lemma hd_JR (hc : (R4 P).Smooth c) (b : Lp ℂ 4 P) (v : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Jj b ((R4 P).U (t • v) c)) (Jj b ((R4 P).D v ((R4 P).U (t • v) c))) t := by
  have h := (hd_mulR (hc.D I) ((R4 P).D 1 b) v t).sub (hd_mulR (hc.D 1) ((R4 P).D I b) v t)
  have e : Jj b ((R4 P).D v ((R4 P).U (t • v) c)) = mul4 P ((R4 P).D 1 b) ((R4 P).U (t • v) ((R4 P).D v ((R4 P).D I c))) - mul4 P ((R4 P).D I b) ((R4 P).U (t • v) ((R4 P).D v ((R4 P).D 1 c))) := by
    rw [Jj, hc.D_U, (hc.D v).D_U, (hc.D v).D_U, hc.D_comm 1 v, hc.D_comm I v]
  rw [e]
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Jj, hc.D_U]; rfl

lemma Ys_hdL (a : ShAdm ρ σ A) (hb : (R4 P).Smooth b) (c : Lp ℂ 4 P) (ε v : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Ys ρ σ A ε ((R4 P).U (t • v) b) c) (Ys ρ σ A ε ((R4 P).D v ((R4 P).U (t • v) b)) c) t := by
  have h1 := hd_mulL hb c v t
  rw [← hb.D_U] at h1
  exact (hd_sp a.locr.bmu h1).sub ((hd_sp a.loc.bmu (hd_JL hb c v t)).const_smul ε)
lemma Ys_hdR (a : ShAdm ρ σ A) (hc : (R4 P).Smooth c) (b : Lp ℂ 4 P) (ε v : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Ys ρ σ A ε b ((R4 P).U (t • v) c)) (Ys ρ σ A ε b ((R4 P).D v ((R4 P).U (t • v) c))) t := by
  have h1 := hd_mulR hc b v t
  rw [← hc.D_U] at h1
  exact (hd_sp a.locr.bmu h1).sub ((hd_sp a.loc.bmu (hd_JR hc b v t)).const_smul ε)

theorem Ys_UL (a : ShAdm ρ σ A) (hε : ε ^ 2 = 1) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) (t : ℝ) (v : ℂ) :
    Ys ρ σ A ε ((R4 P).U (t • v) b) c = (R2 P).sp (Ys ρ σ A ε b c) fun k => cexp (t * (ind A k * KK ρ σ ε v k)) := by
  have h := flow (R := R2 P) (a.kbmu (eps_norm hε) v) (F := fun t : ℝ => Ys ρ σ A ε ((R4 P).U (t • v) b) c) (fun t => by
    have := Ys_hdL a hb.smooth c ε v t
    rwa [Ys_left a hε (hb.U _) hc v] at this) t
  simpa only [zero_smul, (R4 P).zero'] using h

/-- the second wave vector: `l = s - k` -/
noncomputable def LLs (ρ σ : ℝ) (ε v k : ℂ) : ℂ := dsym v k - KK ρ σ ε v k

lemma ShAdm.lbmu (a : ShAdm ρ σ A) (hε : ‖ε‖ ≤ 1) (v : ℂ) : Bmu fun k => ind A k * LLs ρ σ ε v k := by
  simp only [LLs, mul_sub]
  exact (a.loc.mul (dsym_cont v)).bmu.sub (a.kbmu hε v)

theorem Ys_right (a : ShAdm ρ σ A) (hε : ε ^ 2 = 1) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) (v : ℂ) :
    Ys ρ σ A ε b ((R4 P).D v c) = (R2 P).sp (Ys ρ σ A ε b c) fun k => ind A k * LLs ρ σ ε v k := by
  have bd := (a.loc.mul (dsym_cont v)).bmu
  have h1 : (R2 P).sp (Ys ρ σ A ε b c) (fun k => ind A k * dsym v k) = Ys ρ σ A ε ((R4 P).D v b) c + Ys ρ σ A ε b ((R4 P).D v c) := by
    simp only [Ys]
    rw [sp_vsub bd, sp_vsmul _ bd, sp_mmul a.locr.bmu bd, sp_mmul a.loc.bmu bd]
    have e1 : (fun k => ind A k * dsym v k * (ind A k * rt ρ σ k)) = fun k => ind A k * rt ρ σ k * dsym v k := by
      funext k; linear_combination dsym v k * rt ρ σ k * ind_sq A k
    have e2 : (fun k => ind A k * dsym v k * ind A k) = fun k => ind A k * dsym v k := by
      funext k; linear_combination dsym v k * ind_sq A k
    rw [e1, e2, sp_prod a.locr hb.smooth hc.smooth v, sp_J a.loc hb hc v]
    simp only [smul_add]; abel
  simp only [LLs, mul_sub]
  rw [sp_msub bd (a.kbmu (eps_norm hε) v), h1, Ys_left a hε hb hc v]; abel

theorem Ys_UR (a : ShAdm ρ σ A) (hε : ε ^ 2 = 1) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) (t : ℝ) (v : ℂ) :
    Ys ρ σ A ε b ((R4 P).U (t • v) c) = (R2 P).sp (Ys ρ σ A ε b c) fun k => cexp (t * (ind A k * LLs ρ σ ε v k)) := by
  have h := flow (R := R2 P) (a.lbmu (eps_norm hε) v) (F := fun t : ℝ => Ys ρ σ A ε b ((R4 P).U (t • v) c)) (fun t => by
    have := Ys_hdR a hc.smooth b ε v t
    rwa [Ys_right a hε hb (hc.U _) v] at this) t
  simpa only [zero_smul, (R4 P).zero'] using h

/-- translations of both factors act on a sheet by a multiplier -/
theorem Ys_U (a : ShAdm ρ σ A) (hε : ε ^ 2 = 1) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) (y z : ℂ) :
    Ys ρ σ A ε ((R4 P).U y b) ((R4 P).U z c) = (R2 P).sp (Ys ρ σ A ε b c) fun k => cexp (ind A k * (KK ρ σ ε y k + LLs ρ σ ε z k)) := by
  have h1 := Ys_UL a hε hb (hc.U z) 1 y
  have h2 := Ys_UR a hε hb hc 1 z
  have n1 := (a.kbmu (eps_norm hε) y).exp 1
  have n2 := (a.lbmu (eps_norm hε) z).exp 1
  simp only [one_smul, ofReal_one, one_mul] at h1 h2 n1 n2
  rw [h1, h2, sp_mmul n2 n1]
  congr 1; funext k; rw [← Complex.exp_add]; congr 1; ring

/-! ### No growth -/

/-- a function all of whose exponentials are bounded in the mean vanishes -/
lemma zero_of_exp_bdd {μ : Measure ℂ} [IsFiniteMeasure μ] {u : ℂ → ℝ} (hm : Measurable u) {B C : ℝ} (hB : ∀ k, |u k| ≤ B)
    (h : ∀ t : ℝ, ∫ k, Real.exp (t * u k) ∂μ ≤ C) : u =ᵐ[μ] 0 := by
  have ie : ∀ t : ℝ, Integrable (fun k => Real.exp (t * u k)) μ := fun t =>
    Integrable.of_bound (Real.measurable_exp.comp (hm.const_mul t)).aestronglyMeasurable (Real.exp (|t| * B)) (Eventually.of_forall fun k => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _))
  have i2 : Integrable (fun k => u k ^ 2) μ := Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (B ^ 2) (Eventually.of_forall fun k => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB k) 2)
  have key : ∀ t : ℝ, t ^ 2 / 2 * ∫ k, u k ^ 2 ∂μ ≤ 2 * C := by
    intro t
    rw [← integral_const_mul]
    calc _ ≤ ∫ k, (Real.exp (t * u k) + Real.exp ((-t) * u k)) ∂μ := by
          refine integral_mono (i2.const_mul _) ((ie t).add (ie (-t))) fun k => ?_
          have h1 : ∀ x : ℝ, x ^ 2 / 2 ≤ Real.exp x + Real.exp (-x) := by
            intro x
            have a1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
            rw [sq_abs] at a1
            have a2 := Real.add_one_le_exp (-|x|)
            have a3 : Real.exp |x| + Real.exp (-|x|) = Real.exp x + Real.exp (-x) := by
              rcases abs_choice x with h | h <;> rw [h]
              rw [neg_neg, add_comm]
            linarith
          have : (-t) * u k = -(t * u k) := by ring
          simp only [this]
          have := h1 (t * u k)
          rw [mul_pow] at this; linarith
      _ ≤ _ := by rw [integral_add (ie t) (ie (-t))]; linarith [h t, h (-t)]
  have h0 : ∫ k, u k ^ 2 ∂μ = 0 := by
    have hn : 0 ≤ ∫ k, u k ^ 2 ∂μ := integral_nonneg fun k => sq_nonneg _
    by_contra hne
    have hp : 0 < ∫ k, u k ^ 2 ∂μ := lt_of_le_of_ne hn (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * C / ∫ k, u k ^ 2 ∂μ + 1)
    have h1 := key n
    have h2 : 4 * C < (n - 1) * ∫ k, u k ^ 2 ∂μ := by
      have : 4 * C / ∫ k, u k ^ 2 ∂μ < n - 1 := by linarith
      rwa [div_lt_iff₀ hp] at this
    have h3 : (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    nlinarith
  have h1 := (integral_eq_zero_iff_of_nonneg (fun k => sq_nonneg _) i2).1 h0
  filter_upwards [h1] with k hk
  simpa using hk

lemma Ys_bdd (a : ShAdm ρ σ A) (hε : ε ^ 2 = 1) (hb : (R4 P).Smooth b) (c : Lp ℂ 4 P) : ∃ C : ℝ, ∀ y : ℂ, ‖Ys ρ σ A ε ((R4 P).U y b) c‖ ≤ C := by
  obtain ⟨B, hB⟩ := a.locr.bd
  obtain ⟨B', hB'⟩ := a.loc.bd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hB0' : 0 ≤ B' := (norm_nonneg _).trans (hB' 0)
  refine ⟨B * (‖b‖ * ‖c‖) + 1 * (B' * (‖(R4 P).D 1 b‖ * ‖(R4 P).D I c‖ + ‖(R4 P).D I b‖ * ‖(R4 P).D 1 c‖)), fun y => ?_⟩
  rw [Ys]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sp_le a.locr.bmu hB _).trans (mul_le_mul_of_nonneg_left ?_ hB0)
    exact (mul4_norm_le _ _).trans (by rw [LinearIsometry.norm_map])
  · rw [norm_smul]
    refine mul_le_mul (eps_norm hε) ?_ (norm_nonneg _) zero_le_one
    refine (norm_sp_le a.loc.bmu hB' _).trans (mul_le_mul_of_nonneg_left ?_ hB0')
    rw [Jj, hb.D_U, hb.D_U]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> exact (mul4_norm_le _ _).trans (by rw [LinearIsometry.norm_map])

lemma Ys_ind (a : ShAdm ρ σ A) (ε : ℂ) (b c : Lp ℂ 4 P) : (R2 P).sp (Ys ρ σ A ε b c) (ind A) = Ys ρ σ A ε b c := by
  rw [Ys, sp_vsub a.loc.bmu, sp_vsmul _ a.loc.bmu, sp_mmul a.locr.bmu a.loc.bmu, sp_mmul a.loc.bmu a.loc.bmu]
  congr 1
  · congr 1; funext k; linear_combination rt ρ σ k * ind_sq A k
  · congr 2; funext k; exact ind_sq A k

theorem Ys_neg (a : ShAdm ρ σ A) (hA : ∀ k ∈ A, wr ρ σ k < 0) (hε : ε ^ 2 = 1) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) :
    Ys ρ σ A ε b c = 0 := by
  obtain ⟨C, hC⟩ := Ys_bdd a hε hb.smooth c
  have key : ∀ v : ℂ, (fun k => (ind A k * KK ρ σ ε v k).re) =ᵐ[(R2 P).spec (Ys ρ σ A ε b c)] 0 := by
    intro v
    obtain ⟨m1, B, hB⟩ := a.kbmu (eps_norm hε) v
    refine zero_of_exp_bdd (Complex.measurable_re.comp m1) (B := B) (C := C ^ 2) (fun k => (Complex.abs_re_le_norm _).trans (hB k)) fun t => ?_
    have h1 := Ys_UL a hε hb hc (t / 2) v
    have h2 := (R2 P).norm_sp_sq (((a.kbmu (eps_norm hε) v).exp (t / 2)).memLp ((R2 P).spec (Ys ρ σ A ε b c)))
    rw [← h1] at h2
    have h3 : ∀ k, ‖cexp (((t / 2 : ℝ) : ℂ) * (ind A k * KK ρ σ ε v k))‖ ^ 2 = Real.exp (t * (ind A k * KK ρ σ ε v k).re) := by
      intro k
      rw [Complex.norm_exp, ← Real.exp_nat_mul, Complex.re_ofReal_mul]; congr 1; push_cast; ring
    simp only [h3] at h2
    rw [← h2]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC _) 2
  have re1 : ∀ v : ℂ, ∀ k ∈ A, (ind A k * KK ρ σ ε v k).re = 0 → k.im * v.re - k.re * v.im = 0 := by
    intro v k hk h
    have hw := hA k hk
    have hs : √(-wr ρ σ k) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hn : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (a.ne k hk))
    have e : ind A k * KK ρ σ ε v k = (((‖k‖ ^ 2 + ρ ^ 2 - σ ^ 2) / 2 * ⟪k, v⟫_ℝ / ‖k‖ ^ 2 : ℝ) : ℂ) * I - ε * (((k.im * v.re - k.re * v.im) * √(-wr ρ σ k) / ‖k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [ind, hk, Set.indicator_of_mem, KK, rt, not_le.2 hw, if_false, al, dsym, rsym]
      push_cast
      linear_combination ε * (k.im * v.re - k.re * v.im) * √(-wr ρ σ k) / (‖k‖ : ℂ) ^ 2 * I_sq
    rw [e] at h
    have h4 : (k.im * v.re - k.re * v.im) * √(-wr ρ σ k) / ‖k‖ ^ 2 = 0 := by
      rcases eps_cases hε with h5 | h5 <;> rw [h5] at h
      · rw [one_mul, sub_re, re_ofReal_mul, I_re, mul_zero, ofReal_re, zero_sub, neg_eq_zero] at h; exact h
      · rw [neg_one_mul, sub_neg_eq_add, add_re, re_ofReal_mul, I_re, mul_zero, ofReal_re, zero_add] at h; exact h
    rcases div_eq_zero_iff.1 h4 with h5 | h5
    · exact (mul_eq_zero.1 h5).resolve_right hs
    · exact absurd h5 hn
  have h0 : ∀ᵐ k ∂((R2 P).spec (Ys ρ σ A ε b c)), ind A k = 0 := by
    filter_upwards [key 1, key I] with k h1 h2
    by_contra h
    have hk := ind_ne h
    have e1 := re1 1 k hk h1
    have e2 := re1 I k hk h2
    simp at e1 e2
    exact a.ne k hk (Complex.ext e2 e1)
  rw [← Ys_ind a, (R2 P).sp_congr (m' := fun _ => 0 * 1) (a.loc.bmu.memLp _) (by filter_upwards [h0] with k hk; rw [hk, zero_mul]), sp_msmul (Bmu.const 1), zero_smul]

/-- there is no spectrum where the triangle inequality fails -/
theorem prod_neg (a : ShAdm ρ σ A) (hA : ∀ k ∈ A, wr ρ σ k < 0) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) :
    (R2 P).sp (mul4 P b c) (ind A) = 0 := by
  have h1 := Ys_neg a hA (ε := 1) (by norm_num) hb hc
  have h2 := Ys_neg a hA (ε := -1) (by norm_num) hb hc
  have h3 : (R2 P).sp (mul4 P b c) (fun k => ind A k * rt ρ σ k) = 0 := by
    have : (2 : ℂ) • (R2 P).sp (mul4 P b c) (fun k => ind A k * rt ρ σ k) = 0 := by
      rw [← add_zero (0 : Lp ℂ 2 P)]; nth_rewrite 1 [← h1]; rw [← h2, Ys, Ys]; module
    simpa using this
  refine sp_cancel (n := fun k => ind A k * rt ρ σ k) (e := ind A) a.locr.bmu a.loc.bmu ?_ ?_ fun k hk => mul_ne_zero hk ?_
  · rw [sp_mmul a.loc.bmu a.locr.bmu, ← h3]; congr 1; funext k; linear_combination rt ρ σ k * ind_sq A k
  · rw [sp_mmul a.loc.bmu a.loc.bmu]; congr 1; funext k; exact ind_sq A k
  · intro h
    have := rt_sq ρ σ k
    rw [h, zero_pow two_ne_zero] at this
    exact (hA k (ind_ne hk)).ne (by exact_mod_cast this.symm)

/-- sets bounded away from the origin -/
structure Low (A : Set ℂ) : Prop where
  meas : MeasurableSet A
  bdd : ∃ r : ℝ, ∀ k ∈ A, ‖k‖ ≤ r
  low : ∃ r : ℝ, 0 < r ∧ ∀ k ∈ A, r ≤ ‖k‖

lemma Low.inv (a : Low A) : Loc fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨r, hr⟩ := a.bdd
  obtain ⟨δ, h0, hδ⟩ := a.low
  have m1 : Measurable fun k : ℂ => ((‖k‖ ^ 2 : ℝ) : ℂ) := (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
  have m2 : Measurable (ind A) := measurable_const.indicator a.meas
  refine ⟨m2.div m1, ⟨1 / δ ^ 2, fun k => ?_⟩, ⟨r, fun k hk => hr k (ind_ne (left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hk)))⟩⟩
  by_cases h : k ∈ A
  · simp only [ind, h, Set.indicator_of_mem, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_norm]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le (hδ k h) 2)
  · simp only [ind, h, not_false_eq_true, Set.indicator_of_notMem, zero_div, norm_zero]; positivity
lemma Low.ne (a : Low A) {k : ℂ} (h : k ∈ A) : k ≠ 0 := by
  obtain ⟨δ, h0, hδ⟩ := a.low
  rintro rfl
  have := hδ 0 h
  rw [norm_zero] at this; linarith
lemma Low.loc (a : Low A) : Loc (ind A) := by
  obtain ⟨r, hr⟩ := a.bdd
  refine ⟨measurable_const.indicator a.meas, ⟨1, fun k => ?_⟩, ⟨r, fun k hk => hr k (ind_ne hk)⟩⟩
  unfold ind; by_cases h : k ∈ A <;> simp [h]
lemma Low.adm (a : Low A) (ρ σ : ℝ) : ShAdm ρ σ A := by
  refine ⟨a.meas, a.bdd, fun k hk => a.ne hk, fun v => ?_⟩
  obtain ⟨B1, h1⟩ := ((a.inv.mul (al_cont ρ σ)).mul (dsym_cont v)).bd
  obtain ⟨B2, h2⟩ := ((a.inv.mul (rsym_cont v)).mul (rsym_cont v)).bd
  obtain ⟨B3, h3⟩ := (a.inv.mul (g := fun k => (wr ρ σ k : ℂ)) (Complex.continuous_ofReal.comp (wr_cont ρ σ))).bd
  refine ⟨max B1 (√(B2 * B3)), fun k hk => ⟨le_max_of_le_left ?_, le_max_of_le_right (Real.le_sqrt_of_sq_le ?_)⟩⟩
  · have := h1 k
    simp only [ind, hk, Set.indicator_of_mem] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  · have e2 := h2 k
    have e3 := h3 k
    simp only [ind, hk, Set.indicator_of_mem] at e2 e3
    have e : ‖rsym v k * rt ρ σ k / ((‖k‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 = ‖1 / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k * rsym v k‖ * ‖1 / ((‖k‖ ^ 2 : ℝ) : ℂ) * (wr ρ σ k : ℂ)‖ := by
      rw [← norm_pow, ← norm_mul, ← rt_sq]; congr 1; ring
    rw [e]; exact mul_le_mul e2 e3 (norm_nonneg _) ((norm_nonneg _).trans e2)

lemma sp_unim {f : Lp ℂ 2 P} {m : ℂ → ℂ} (h : Bmu m) (h1 : ∀ k, ‖m k‖ = 1) : ‖(R2 P).sp f m‖ = ‖f‖ := by
  have h2 := (R2 P).norm_sp_sq (h.memLp ((R2 P).spec f))
  simp only [h1, one_pow] at h2
  rw [integral_const, smul_eq_mul, mul_one, spec_univ] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

lemma ind_mul_zero {f : ℂ → ℂ} (h : ∀ k ∈ A, f k = 0) (k : ℂ) : ind A k * f k = 0 := by
  by_cases hk : k ∈ A
  · rw [h k hk, mul_zero]
  · simp [ind, hk]

/-- on the fold circles, where `det(k,l) = 0`, the antisymmetric part vanishes -/
theorem Jj_fold (a : Low A) (hA : ∀ k ∈ A, wr ρ σ k = 0) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) :
    (R2 P).sp (Jj b c) (ind A) = 0 := by
  have ad := a.adm ρ σ
  have r0 : ∀ k, ind A k * rt ρ σ k = 0 := ind_mul_zero fun k hk => by simp [rt, hA k hk]
  have bk : ∀ v, Bmu fun k => ind A k * KK ρ σ 1 v k := fun v => ad.kbmu (by simp) v
  have b1 := ad.loc.bmu
  -- the law for the antisymmetric part
  have law : ∀ (b' : Lp ℂ 4 P), (R4 P).Helm ρ b' → ∀ v : ℂ, (R2 P).sp (Jj ((R4 P).D v b') c) (ind A) = (R2 P).sp ((R2 P).sp (Jj b' c) (ind A)) fun k => ind A k * KK ρ σ 1 v k := by
    intro b' hb' v
    have h := Ys_left ad (ε := 1) (by norm_num) hb' hc v
    have e : ∀ b'' : Lp ℂ 4 P, Ys ρ σ A 1 b'' c = -(R2 P).sp (Jj b'' c) (ind A) := by
      intro b''
      rw [Ys, show (fun k => ind A k * rt ρ σ k) = fun k => 0 * 1 by funext k; rw [r0, zero_mul], sp_msmul (Bmu.const 1)]; module
    rw [e, e, ← neg_one_smul ℂ ((R2 P).sp (Jj b' c) (ind A)), sp_vsmul _ (bk v), neg_one_smul, neg_inj] at h
    exact h
  have bq : ∀ v : ℂ, Bmu fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k := fun v => (a.inv.mul (rsym_cont v)).bmu
  -- the law for the product
  have lawM : ∀ (b' : Lp ℂ 4 P), (R4 P).Helm ρ b' → ∀ v : ℂ, (R2 P).sp (mul4 P ((R4 P).D v b') c) (ind A)
      = (R2 P).sp ((R2 P).sp (mul4 P b' c) (ind A)) (fun k => ind A k * KK ρ σ 1 v k) - (R2 P).sp ((R2 P).sp (Jj b' c) (ind A)) fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k := by
    intro b' hb' v
    have h := sp_left a.inv hb' hc v
    rw [sp_mmul b1 (bk v), sp_mmul b1 (bq v)]
    have e1 : (fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) = ind A := by
      funext k
      by_cases hk : k ∈ A
      · rw [div_mul_cancel₀]; exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 (a.ne hk))
      · simp [ind, hk]
    rw [e1] at h
    rw [h]
    congr 2
    · funext k
      rw [KK]; linear_combination al ρ σ k * dsym v k / ((‖k‖ ^ 2 : ℝ) : ℂ) * (-ind_sq A k) - (ind A k * rsym v k / ((‖k‖ ^ 2 : ℝ) : ℂ)) * r0 k
    · funext k
      linear_combination -(rsym v k / ((‖k‖ ^ 2 : ℝ) : ℂ)) * ind_sq A k
  have re0 : ∀ v k, (ind A k * KK ρ σ 1 v k).re = 0 := by
    intro v k
    have : ind A k * KK ρ σ 1 v k = ind A k * ((((‖k‖ ^ 2 + ρ ^ 2 - σ ^ 2) / 2 * ⟪k, v⟫_ℝ / ‖k‖ ^ 2 : ℝ) : ℂ) * I) := by
      rw [KK, al, dsym]; push_cast; linear_combination (rsym v k / (‖k‖ : ℂ) ^ 2) * r0 k
    rw [this]
    by_cases hk : k ∈ A
    · rw [show ind A k = 1 by simp [ind, hk], one_mul, re_ofReal_mul, I_re, mul_zero]
    · rw [show ind A k = 0 by simp [ind, hk], zero_mul, zero_re]
  have un : ∀ (v : ℂ) (t : ℝ) (k : ℂ), ‖cexp (t * (ind A k * KK ρ σ 1 v k))‖ = 1 := by
    intro v t k
    rw [Complex.norm_exp, Complex.re_ofReal_mul, re0, mul_zero, Real.exp_zero]
  have key : ∀ v : ℂ, (R2 P).sp ((R2 P).sp (Jj b c) (ind A)) (fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k) = 0 := by
    intro v
    set Jt : ℝ → Lp ℂ 2 P := fun t => (R2 P).sp (Jj ((R4 P).U (t • v) b) c) (ind A) with hJt
    set Mt : ℝ → Lp ℂ 2 P := fun t => (R2 P).sp (mul4 P ((R4 P).U (t • v) b) c) (ind A) with hMt
    have dJ : ∀ t, HasDerivAt Jt ((R2 P).sp (Jt t) fun k => ind A k * KK ρ σ 1 v k) t := fun t => by
      have := hd_sp b1 (hd_JL hb.smooth c v t)
      rwa [law _ (hb.U _) v] at this
    have dM : ∀ t, HasDerivAt Mt ((R2 P).sp (Mt t) (fun k => ind A k * KK ρ σ 1 v k) - (R2 P).sp (Jt t) fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k) t := fun t => by
      have h1 := hd_mulL hb.smooth c v t
      rw [← hb.smooth.D_U] at h1
      have := hd_sp b1 h1
      rwa [lawM _ (hb.U _) v] at this
    have eJ := fun t => flow (bk v) dJ t
    have dF : ∀ t, HasDerivAt (fun t : ℝ => Mt t + t • (R2 P).sp (Jt t) fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k)
        ((R2 P).sp (Mt t + t • (R2 P).sp (Jt t) fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k) fun k => ind A k * KK ρ σ 1 v k) t := by
      intro t
      have h1 := (dM t).add ((hasDerivAt_id t).smul (hd_sp (bq v) (dJ t)))
      refine h1.congr_deriv ?_
      have h2 : ∀ x : Lp ℂ 2 P, t • x = (t : ℂ) • x := fun x => (Complex.coe_smul t x).symm
      rw [sp_vadd _ (bk v), h2 ((R2 P).sp (Jt t) _), sp_vsmul _ (bk v), id, one_smul, h2, sp_mmul (bk v) (bq v), sp_mmul (bq v) (bk v)]
      have : (fun k => ind A k * KK ρ σ 1 v k * (ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k)) = fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k * (ind A k * KK ρ σ 1 v k) := by funext k; ring
      rw [this]; abel
    have eF := fun t => flow (bk v) dF t
    set Z := (R2 P).sp (Jt 0) fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k with hZ
    have nZ : ∀ t, ‖(R2 P).sp (Jt t) fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k‖ = ‖Z‖ := by
      intro t
      have e1 : (R2 P).sp (Jt t) (fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k) = (R2 P).sp Z fun k => cexp (t * (ind A k * KK ρ σ 1 v k)) := by
        rw [eJ t, sp_mmul ((bk v).exp t) (bq v), hZ, sp_mmul (bq v) ((bk v).exp t)]
        congr 1; funext k; ring
      rw [e1, sp_unim ((bk v).exp t) (un v t)]
    obtain ⟨B, hB⟩ := ad.loc.bd
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have nM : ∀ t, ‖Mt t‖ ≤ B * (‖b‖ * ‖c‖) := fun t =>
      (norm_sp_le b1 hB _).trans (mul_le_mul_of_nonneg_left ((mul4_norm_le _ _).trans (by rw [LinearIsometry.norm_map])) hB0)
    have bd : ∀ t : ℝ, |t| * ‖Z‖ ≤ 2 * (B * (‖b‖ * ‖c‖)) := by
      intro t
      have h1 : ‖Mt t + t • (R2 P).sp (Jt t) fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k‖ ≤ B * (‖b‖ * ‖c‖) := by
        rw [eF t, sp_unim ((bk v).exp t) (un v t), zero_smul, add_zero]; exact nM 0
      have h2 : ‖t • (R2 P).sp (Jt t) fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k‖ = |t| * ‖Z‖ := by rw [norm_smul, nZ, Real.norm_eq_abs]
      rw [← h2]
      have h3 := norm_sub_le (Mt t + t • (R2 P).sp (Jt t) fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k) (Mt t)
      rw [add_sub_cancel_left] at h3
      linarith [nM t]
    have hz : Z = 0 := by
      by_contra h
      have hp : 0 < ‖Z‖ := norm_pos_iff.2 h
      have := bd ((2 * (B * (‖b‖ * ‖c‖)) + 1) / ‖Z‖)
      rw [abs_of_nonneg (by positivity), div_mul_cancel₀ _ hp.ne'] at this
      linarith
    rw [hZ, hJt] at hz
    simpa only [zero_smul, (R4 P).zero'] using hz
  have h1 := ae_of_sp_zero ((bq 1).memLp _) (key 1)
  have h2 := ae_of_sp_zero ((bq I).memLp _) (key I)
  have h0 : ∀ᵐ k ∂((R2 P).spec ((R2 P).sp (Jj b c) (ind A))), ind A k = 0 := by
    filter_upwards [h1, h2] with k h1 h2
    by_contra h
    have hk := ind_ne h
    have hn : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 (a.ne hk))
    have e1 := (mul_eq_zero.1 h1).resolve_left (div_ne_zero h hn)
    have e2 := (mul_eq_zero.1 h2).resolve_left (div_ne_zero h hn)
    simp [rsym] at e1 e2
    exact a.ne hk (Complex.ext e2 e1)
  have e : (R2 P).sp ((R2 P).sp (Jj b c) (ind A)) (ind A) = (R2 P).sp (Jj b c) (ind A) := by
    rw [sp_mmul b1 b1]; congr 1; funext k; exact ind_sq A k
  rw [← e, (R2 P).sp_congr (m' := fun _ => 0 * 1) (b1.memLp _) (by filter_upwards [h0] with k hk; rw [hk, zero_mul]), sp_msmul (Bmu.const 1), zero_smul]
end Dodecagonal
