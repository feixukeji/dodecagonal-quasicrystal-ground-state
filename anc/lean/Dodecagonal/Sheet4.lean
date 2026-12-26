import Dodecagonal.Sheet3

/-! # The two wave vectors on a sheet as functions of their sum -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ContDiff
open Rep

variable {ρ σ : ℝ} {A : Set ℂ} {ε : ℝ}

/-- the first wave vector on the sheet `ε = ±1`, as a function of the sum `s` -/
noncomputable def kk (ρ σ ε : ℝ) (s : ℂ) : ℂ := s * ((((‖s‖ ^ 2 + ρ ^ 2 - σ ^ 2) / 2 : ℝ) : ℂ) - I * ((ε * √(wr ρ σ s) : ℝ) : ℂ)) / ((‖s‖ ^ 2 : ℝ) : ℂ)
/-- the second wave vector -/
noncomputable def ll (ρ σ ε : ℝ) (s : ℂ) : ℂ := s - kk ρ σ ε s

lemma kk_meas (ρ σ ε : ℝ) : Measurable (kk ρ σ ε) := by
  have m1 : Measurable fun k : ℂ => ((‖k‖ ^ 2 : ℝ) : ℂ) := (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
  have m2 : Measurable fun s : ℂ => (((‖s‖ ^ 2 + ρ ^ 2 - σ ^ 2) / 2 : ℝ) : ℂ) := (Complex.continuous_ofReal.comp (by fun_prop)).measurable
  have m3 : Measurable fun s : ℂ => ((ε * √(wr ρ σ s) : ℝ) : ℂ) := (Complex.continuous_ofReal.comp (continuous_const.mul (wr_cont ρ σ).sqrt)).measurable
  exact (measurable_id.mul (m2.sub (m3.const_mul I))).div m1
lemma ll_meas (ρ σ ε : ℝ) : Measurable (ll ρ σ ε) := measurable_id.sub (kk_meas ρ σ ε)
lemma kk_add_ll (ρ σ ε : ℝ) (s : ℂ) : kk ρ σ ε s + ll ρ σ ε s = s := by rw [ll]; ring

/-- `ρ²|s|² = (k·s)² + det(k,s)²` -/
lemma wr_eq (ρ σ : ℝ) (s : ℂ) : wr ρ σ s = ρ ^ 2 * ‖s‖ ^ 2 - ((‖s‖ ^ 2 + ρ ^ 2 - σ ^ 2) / 2) ^ 2 := by rw [wr]; ring
lemma wr_le (ρ σ : ℝ) (s : ℂ) : wr ρ σ s ≤ ρ ^ 2 * ‖s‖ ^ 2 := by rw [wr_eq]; nlinarith [sq_nonneg ((‖s‖ ^ 2 + ρ ^ 2 - σ ^ 2) / 2)]
lemma wr_zero_le (ρ σ : ℝ) : wr ρ σ 0 ≤ 0 := by have := wr_le ρ σ 0; simpa using this

lemma kk_norm (hρ : 0 < ρ) (hε : ε ^ 2 = 1) {s : ℂ} (hs : s ≠ 0) (hw : 0 ≤ wr ρ σ s) : ‖kk ρ σ ε s‖ = ρ := by
  have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs
  have h1 : ‖(((‖s‖ ^ 2 + ρ ^ 2 - σ ^ 2) / 2 : ℝ) : ℂ) - I * ((ε * √(wr ρ σ s) : ℝ) : ℂ)‖ ^ 2 = ρ ^ 2 * ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have e1 : ((((‖s‖ ^ 2 + ρ ^ 2 - σ ^ 2) / 2 : ℝ) : ℂ) - I * ((ε * √(wr ρ σ s) : ℝ) : ℂ)).re = (‖s‖ ^ 2 + ρ ^ 2 - σ ^ 2) / 2 := by
      rw [sub_re, ofReal_re, mul_comm, re_ofReal_mul, I_re, mul_zero, sub_zero]
    have e2 : ((((‖s‖ ^ 2 + ρ ^ 2 - σ ^ 2) / 2 : ℝ) : ℂ) - I * ((ε * √(wr ρ σ s) : ℝ) : ℂ)).im = -(ε * √(wr ρ σ s)) := by
      rw [sub_im, ofReal_im, mul_comm, im_ofReal_mul, I_im, mul_one, zero_sub]
    rw [e1, e2]
    have h2 := Real.sq_sqrt hw
    have h3 := wr_eq ρ σ s
    have : -(ε * √(wr ρ σ s)) * -(ε * √(wr ρ σ s)) = wr ρ σ s := by
      calc _ = ε ^ 2 * √(wr ρ σ s) ^ 2 := by ring
        _ = _ := by rw [hε, h2, one_mul]
    rw [this, h3]; ring
  have h2 : ‖kk ρ σ ε s‖ ^ 2 = ρ ^ 2 := by
    rw [kk, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), div_pow, mul_pow, h1]; field_simp
  exact (pow_left_inj₀ (norm_nonneg _) hρ.le two_ne_zero).1 h2

lemma ll_eq (ρ σ ε : ℝ) {s : ℂ} (hs : s ≠ 0) : ll ρ σ ε s = kk σ ρ (-ε) s := by
  have hn : (‖s‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hs
  have e : wr σ ρ s = wr ρ σ s := by rw [wr, wr]; ring
  rw [ll, kk, kk, e]; push_cast; field_simp; ring
lemma ll_norm (hσ : 0 < σ) (hε : ε ^ 2 = 1) {s : ℂ} (hs : s ≠ 0) (hw : 0 ≤ wr ρ σ s) : ‖ll ρ σ ε s‖ = σ := by
  rw [ll_eq ρ σ ε hs]
  exact kk_norm hσ (by rw [neg_sq]; exact hε) hs (by rw [wr] at hw ⊢; linarith)

/-- the two sheets are disjoint where `w > 0` -/
lemma ll_ne {s : ℂ} (hw : 0 < wr ρ σ s) : ll ρ σ 1 s ≠ ll ρ σ (-1) s := by
  have hs : s ≠ 0 := by rintro rfl; linarith [wr_zero_le ρ σ]
  have hn : ((‖s‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hs)
  intro h
  have h1 : kk ρ σ 1 s - kk ρ σ (-1) s = 0 := by rw [ll, ll] at h; linear_combination -h
  have h2 : kk ρ σ 1 s - kk ρ σ (-1) s = -(2 * I * s * ((√(wr ρ σ s) : ℝ) : ℂ)) / ((‖s‖ ^ 2 : ℝ) : ℂ) := by
    rw [kk, kk]; push_cast; ring
  rw [h2] at h1
  have h3 : ((√(wr ρ σ s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hw).ne'
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hs) h3)) hn h1

/-- the character `exp i(k·y + l·z)` on a sheet -/
noncomputable def eS (ρ σ ε : ℝ) (y z s : ℂ) : ℂ := cexp (dsym y (kk ρ σ ε s) + dsym z (ll ρ σ ε s))
lemma dsym_re (v k : ℂ) : (dsym v k).re = 0 := by rw [dsym, re_ofReal_mul, I_re, mul_zero]
lemma eS_norm (ρ σ ε : ℝ) (y z s : ℂ) : ‖eS ρ σ ε y z s‖ = 1 := by
  rw [eS, Complex.norm_exp, add_re, dsym_re, dsym_re, add_zero, Real.exp_zero]
lemma eS_bmu (ρ σ ε : ℝ) (y z : ℂ) : Bmu (eS ρ σ ε y z) :=
  ⟨Complex.measurable_exp.comp (((dsym_cont y).measurable.comp (kk_meas ρ σ ε)).add ((dsym_cont z).measurable.comp (ll_meas ρ σ ε))), 1, fun s => (eS_norm ρ σ ε y z s).le⟩
lemma eS_zero (ρ σ ε : ℝ) (s : ℂ) : eS ρ σ ε 0 0 s = 1 := by simp [eS, dsym]

lemma KK_eq {v s : ℂ} (hw : 0 ≤ wr ρ σ s) : KK ρ σ ε v s = dsym v (kk ρ σ ε s) := by
  have h1 : kk ρ σ ε s = (((‖s‖ ^ 2 + ρ ^ 2 - σ ^ 2) / 2 / ‖s‖ ^ 2 : ℝ) : ℂ) * s + ((ε * √(wr ρ σ s) / ‖s‖ ^ 2 : ℝ) : ℂ) * (-I * s) := by
    rw [kk]; push_cast; ring
  have h2 : ∀ a b : ℝ, ∀ x y : ℂ, dsym v ((a : ℂ) * x + (b : ℂ) * y) = a * dsym v x + b * dsym v y := by
    intro a b x y
    simp only [dsym]
    rw [show (a : ℂ) * x = a • x from (Complex.real_smul).symm, show (b : ℂ) * y = b • y from (Complex.real_smul).symm, inner_add_left, real_inner_smul_left, real_inner_smul_left]; push_cast; ring
  have h3 : dsym v (-I * s) = rsym v s := by
    simp only [dsym, rsym, Complex.inner]; congr 2; simp; ring
  rw [h1, h2, h3, KK, al, rt, if_pos hw]; push_cast; ring
lemma KKLL {y z s : ℂ} (hw : 0 ≤ wr ρ σ s) : cexp (KK ρ σ ε y s + LLs ρ σ ε z s) = eS ρ σ ε y z s := by
  have : ∀ x y : ℂ, dsym z (x - y) = dsym z x - dsym z y := by
    intro x y; simp only [dsym]; rw [inner_sub_left]; push_cast; ring
  rw [LLs, KK_eq hw, KK_eq hw, eS, ll, this]

/-- the open annulus -/
def Apos (ρ σ : ℝ) : Set ℂ := {s | 0 < wr ρ σ s}
/-- the fold circles -/
def Afold (ρ σ : ℝ) : Set ℂ := {s | wr ρ σ s = 0 ∧ s ≠ 0}

lemma norm_le_of_wr (hρ : 0 < ρ) (hσ : 0 < σ) {s : ℂ} (h : 0 ≤ wr ρ σ s) : ‖s‖ ≤ ρ + σ := by
  have h1 : ‖s‖ ^ 2 ≤ (ρ + σ) ^ 2 := by
    rw [wr] at h
    have h2 : |(ρ ^ 2 + σ ^ 2 - ‖s‖ ^ 2) / 2| ≤ |ρ * σ| := sq_le_sq.1 (by nlinarith)
    rw [abs_of_pos (mul_pos hρ hσ)] at h2
    nlinarith [(abs_le.1 h2).1]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

lemma dsym_norm_le (v k : ℂ) : ‖dsym v k‖ ≤ ‖k‖ * ‖v‖ := by
  rw [dsym, norm_mul, norm_I, mul_one, Complex.norm_real]; exact norm_inner_le_norm k v
lemma rsym_norm_le (v k : ℂ) : ‖rsym v k‖ ≤ ‖k‖ * ‖v‖ := by
  have h3 : dsym v (-I * k) = rsym v k := by
    simp only [dsym, rsym, Complex.inner]; congr 2; simp; ring
  rw [← h3]; refine (dsym_norm_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_neg, norm_I, one_mul]

lemma Apos_adm (hρ : 0 < ρ) (hσ : 0 < σ) : ShAdm ρ σ (Apos ρ σ) := by
  have h0 : ∀ k ∈ Apos ρ σ, k ≠ 0 := by
    rintro k hk rfl; have : 0 < wr ρ σ 0 := hk; linarith [wr_zero_le ρ σ]
  refine ⟨measurableSet_lt measurable_const (wr_cont ρ σ).measurable, ⟨ρ + σ, fun k hk => norm_le_of_wr hρ hσ (le_of_lt hk)⟩, h0, fun v => ⟨ρ * ‖v‖, fun k hk => ?_⟩⟩
  have hw : 0 < wr ρ σ k := hk
  have hn : 0 < ‖k‖ := norm_pos_iff.2 (h0 k hk)
  have a1 : ‖al ρ σ k‖ ≤ ρ * ‖k‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : ‖al ρ σ k‖ ^ 2 = ((‖k‖ ^ 2 + ρ ^ 2 - σ ^ 2) / 2) ^ 2 := by
      rw [al, ← ofReal_ofNat, ← ofReal_div, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [this, mul_pow]; linarith [wr_eq ρ σ k]
  have a2 : ‖rt ρ σ k‖ ≤ ρ * ‖k‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [rt_norm_sq, abs_of_pos hw, mul_pow]; exact wr_le ρ σ k
  constructor
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), div_le_iff₀ (by positivity)]
    calc _ ≤ (ρ * ‖k‖) * (‖k‖ * ‖v‖) := mul_le_mul a1 (dsym_norm_le v k) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), div_le_iff₀ (by positivity)]
    calc _ ≤ (‖k‖ * ‖v‖) * (ρ * ‖k‖) := mul_le_mul (rsym_norm_le v k) a2 (norm_nonneg _) (by positivity)
      _ = _ := by ring

lemma Afold_low (hρ : 0 < ρ) (hσ : 0 < σ) : Low (Afold ρ σ) := by
  refine ⟨((isClosed_eq (wr_cont ρ σ) continuous_const).measurableSet).inter (measurableSet_singleton (0 : ℂ)).compl, ⟨ρ + σ, fun k hk => norm_le_of_wr hρ hσ hk.1.ge⟩, ?_⟩
  have hf : ∀ k ∈ Afold ρ σ, ‖k‖ = ρ + σ ∨ (‖k‖ = |ρ - σ| ∧ ρ ≠ σ) := by
    rintro k ⟨h1, h2⟩
    have h3 : (‖k‖ ^ 2 - (ρ + σ) ^ 2) * (‖k‖ ^ 2 - (ρ - σ) ^ 2) = 0 := by rw [wr] at h1; linear_combination -4 * h1
    rcases mul_eq_zero.1 h3 with h | h
    · left; exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by linarith)
    · right
      constructor
      · exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; linarith)
      · rintro rfl
        rw [sub_self, zero_pow two_ne_zero, sub_zero] at h
        exact h2 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))
  by_cases h : ρ = σ
  · exact ⟨ρ + σ, by positivity, fun k hk => by
      rcases hf k hk with h1 | h1
      · exact h1.ge
      · exact absurd h h1.2⟩
  · refine ⟨|ρ - σ|, abs_pos.2 (sub_ne_zero.2 h), fun k hk => ?_⟩
    rcases hf k hk with h1 | h1
    · rw [h1, abs_le]; constructor <;> linarith
    · exact h1.1.ge
end Dodecagonal
