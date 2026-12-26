import Dodecagonal.Sheet6

/-! # The product of two Helmholtz fields is the sum of its parts on the two sheets -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ContDiff
open Rep

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}
lemma ae_mem_of_ind {A : Set ℂ} (hA : MeasurableSet A) {f : X} (h : R.sp f (ind A) = f) : ∀ᵐ k ∂(R.spec f), k ∈ A := by
  have h1 : R.sp f (fun k => 1 - ind A k) = 0 := by
    rw [sp_msub (Bmu.const 1) (ind_bmu hA), h, R.sp_one, sub_self]
  have h2 := ae_of_sp_zero (((Bmu.const 1).sub (ind_bmu hA)).memLp _) h1
  filter_upwards [h2] with k hk
  by_contra h3
  simp [ind, h3] at hk
lemma ind_of_ae_mem {A : Set ℂ} (hA : MeasurableSet A) {f : X} (h : ∀ᵐ k ∂(R.spec f), k ∈ A) : R.sp f (ind A) = f := by
  conv_rhs => rw [← R.sp_one (f := f)]
  exact R.sp_congr ((ind_bmu hA).memLp _) (by filter_upwards [h] with k hk; simp [ind, hk])
lemma sp_congr_on {A : Set ℂ} (hA : MeasurableSet A) {f : X} (h : R.sp f (ind A) = f) {m n : ℂ → ℂ} (hm : MemLp m 2 (R.spec f)) (e : ∀ k ∈ A, m k = n k) : R.sp f m = R.sp f n :=
  R.sp_congr hm (by filter_upwards [ae_mem_of_ind hA h] with k hk; exact e k hk)
/-- a vector whose localizations vanish is zero -/
lemma zero_of_loc {A : Set ℂ} {B : ℕ → Set ℂ} (hA : MeasurableSet A) (hB : ∀ n, MeasurableSet (B n)) (hAB : ∀ k ∈ A, ∃ n, k ∈ B n) {f : X}
    (h : R.sp f (ind A) = f) (h0 : ∀ n, R.sp f (ind (B n)) = 0) : f = 0 := by
  have h1 : ∀ᵐ k ∂(R.spec f), ∀ n, ind (B n) k = 0 := ae_all_iff.2 fun n => ae_of_sp_zero ((ind_bmu (hB n)).memLp _) (h0 n)
  have h2 : R.sp f (ind A) = R.sp f fun k => 0 * 1 := R.sp_congr ((ind_bmu hA).memLp _) (by
    filter_upwards [h1] with k hk
    by_cases h3 : k ∈ A
    · obtain ⟨n, hn⟩ := hAB k h3
      have := hk n
      simp [ind, hn] at this
    · simp [ind, h3])
  rw [← h, h2, sp_msmul (Bmu.const 1), zero_smul]
lemma sp_ind_sp {A : Set ℂ} (hA : MeasurableSet A) {f : X} (h : R.sp f (ind A) = f) {m : ℂ → ℂ} (hm : MemLp m 2 (R.spec f)) : R.sp (R.sp f m) (ind A) = R.sp f m := by
  rw [R.sp_sp hm (ind_bmu hA)]
  refine R.sp_congr (R.bdd_memLp (ind_bmu hA).1.aestronglyMeasurable (ind_norm_le A) hm) ?_
  filter_upwards [ae_mem_of_ind hA h] with k hk
  simp [ind, hk]
end Rep

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {ρ σ : ℝ} {b c : Lp ℂ 4 P}

/-! ### The fold circles -/
section fold
variable {A : Set ℂ} (a : Low A) (hA : ∀ k ∈ A, wr ρ σ k = 0)
include a hA

lemma fold_left (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) (v : ℂ) : (R2 P).sp (mul4 P ((R4 P).D v b) c) (ind A)
      = (R2 P).sp ((R2 P).sp (mul4 P b c) (ind A)) (fun k => ind A k * KK ρ σ 1 v k) := by
  have ad := a.adm ρ σ
  have r0 : ∀ k, ind A k * rt ρ σ k = 0 := ind_mul_zero fun k hk => by simp [rt, hA k hk]
  have b1 := ad.loc.bmu
  have bk : Bmu fun k => ind A k * KK ρ σ 1 v k := ad.kbmu (by simp) v
  have h := sp_left a.inv hb hc v
  have e1 : (fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) = ind A := by
    funext k
    by_cases hk : k ∈ A
    · rw [div_mul_cancel₀]; exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 (a.ne hk))
    · simp [ind, hk]
  have e2 : (R2 P).sp (Jj b c) (fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k) = 0 := by
    have bq : Bmu fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k := (a.inv.mul (rsym_cont v)).bmu
    have : (fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k) = fun k => ind A k / ((‖k‖ ^ 2 : ℝ) : ℂ) * rsym v k * ind A k := by
      funext k; linear_combination -(rsym v k / ((‖k‖ ^ 2 : ℝ) : ℂ)) * ind_sq A k
    rw [this, ← sp_mmul b1 bq, Jj_fold a hA hb hc, sp_vzero bq]
  rw [e1, e2, sub_zero] at h
  rw [h, sp_mmul b1 bk]
  congr 1; funext k
  rw [KK]; linear_combination al ρ σ k * dsym v k / ((‖k‖ ^ 2 : ℝ) : ℂ) * (-ind_sq A k) - (ind A k * rsym v k / ((‖k‖ ^ 2 : ℝ) : ℂ)) * r0 k

lemma fold_right (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) (v : ℂ) : (R2 P).sp (mul4 P b ((R4 P).D v c)) (ind A)
      = (R2 P).sp ((R2 P).sp (mul4 P b c) (ind A)) (fun k => ind A k * LLs ρ σ 1 v k) := by
  have ad := a.adm ρ σ
  have b1 := ad.loc.bmu
  have bd := (ad.loc.mul (dsym_cont v)).bmu
  have h := sp_prod ad.loc hb.smooth hc.smooth v
  rw [fold_left a hA hb hc v] at h
  simp only [LLs, mul_sub]
  rw [sp_msub bd (ad.kbmu (by simp) v), sp_mmul b1 bd]
  have : (fun k => ind A k * dsym v k * ind A k) = fun k => ind A k * dsym v k := by funext k; linear_combination dsym v k * ind_sq A k
  rw [this, h]; abel

lemma fold_U (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) (y z : ℂ) : (R2 P).sp (mul4 P ((R4 P).U y b) ((R4 P).U z c)) (ind A)
      = (R2 P).sp ((R2 P).sp (mul4 P b c) (ind A)) (eS ρ σ 1 y z) := by
  have ad := a.adm ρ σ
  have b1 := ad.loc.bmu
  have h1 : ∀ c' : Lp ℂ 4 P, (R4 P).Helm σ c' → (R2 P).sp (mul4 P ((R4 P).U y b) c') (ind A) = (R2 P).sp ((R2 P).sp (mul4 P b c') (ind A)) fun k => cexp ((1 : ℝ) * (ind A k * KK ρ σ 1 y k)) := by
    intro c' hc'
    have h := flow (R := R2 P) (ad.kbmu (ε := 1) (by simp) y) (F := fun t : ℝ => (R2 P).sp (mul4 P ((R4 P).U (t • y) b) c') (ind A)) (fun t => by
      have := hd_sp b1 (hd_mulL hb.smooth c' y t)
      rwa [← hb.smooth.D_U, fold_left a hA (hb.U _) hc' y] at this) 1
    simpa only [zero_smul, one_smul, (R4 P).zero'] using h
  have h2 : (R2 P).sp (mul4 P b ((R4 P).U z c)) (ind A) = (R2 P).sp ((R2 P).sp (mul4 P b c) (ind A)) fun k => cexp ((1 : ℝ) * (ind A k * LLs ρ σ 1 z k)) := by
    have h := flow (R := R2 P) (ad.lbmu (ε := 1) (by simp) z) (F := fun t : ℝ => (R2 P).sp (mul4 P b ((R4 P).U (t • z) c)) (ind A)) (fun t => by
      have := hd_sp b1 (hd_mulR hc.smooth b z t)
      rwa [← hc.smooth.D_U, fold_right a hA hb (hc.U _) z] at this) 1
    simpa only [zero_smul, one_smul, (R4 P).zero'] using h
  have n1 := (ad.kbmu (ε := 1) (by simp) y).exp 1
  have n2 := (ad.lbmu (ε := 1) (by simp) z).exp 1
  have hi : (R2 P).sp ((R2 P).sp (mul4 P b c) (ind A)) (ind A) = (R2 P).sp (mul4 P b c) (ind A) := by
    rw [sp_mmul b1 b1]; congr 1; funext k; exact ind_sq A k
  rw [h1 _ (hc.U z), h2, sp_mmul n2 n1]
  refine sp_congr_on a.meas hi ((n1.mul n2).memLp _) fun k hk => ?_
  rw [← KKLL (ε := 1) (hA k hk).ge, ← Complex.exp_add]
  congr 1
  simp only [ind, hk, Set.indicator_of_mem, ofReal_one, one_mul]
end fold

/-! ### Outside the annulus -/
lemma neg_zero' (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c) : (R2 P).sp (mul4 P b c) (ind {s | wr ρ σ s < 0 ∧ s ≠ 0}) = 0 := by
  have hm : MeasurableSet {s : ℂ | wr ρ σ s < 0 ∧ s ≠ 0} := (measurableSet_lt (wr_cont ρ σ).measurable measurable_const).inter (measurableSet_singleton (0 : ℂ)).compl
  have hBm : ∀ n : ℕ, MeasurableSet ({s : ℂ | wr ρ σ s < 0} ∩ ({s | ‖s‖ ≤ n} ∩ {s | 1 / ((n : ℝ) + 1) ≤ ‖s‖})) := fun n =>
    (measurableSet_lt (wr_cont ρ σ).measurable measurable_const).inter ((measurableSet_le measurable_norm measurable_const).inter (measurableSet_le measurable_const measurable_norm))
  have hL : ∀ n : ℕ, Low ({s : ℂ | wr ρ σ s < 0} ∩ ({s | ‖s‖ ≤ n} ∩ {s | 1 / ((n : ℝ) + 1) ≤ ‖s‖})) := fun n =>
    ⟨hBm n, ⟨n, fun k hk => hk.2.1⟩, ⟨1 / ((n : ℝ) + 1), by positivity, fun k hk => hk.2.2⟩⟩
  refine zero_of_loc (R := R2 P) hm hBm ?_ ?_ fun n => ?_
  · rintro k ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖k‖ (1 / ‖k‖))
    have hp : 0 < ‖k‖ := norm_pos_iff.2 h2
    refine ⟨n, h1, (le_max_left _ _).trans hn, ?_⟩
    have h3 := (le_max_right _ _).trans hn
    show 1 / ((n : ℝ) + 1) ≤ ‖k‖
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hp] at h3
    nlinarith
  · rw [sp_mmul (ind_bmu hm) (ind_bmu hm)]; congr 1; funext k; exact ind_sq _ k
  · rw [sp_mmul (ind_bmu hm) (ind_bmu (hBm n)), ← prod_neg ((hL n).adm ρ σ) (fun k hk => hk.1) hb hc]
    congr 1; funext k
    by_cases h : k ∈ ({s : ℂ | wr ρ σ s < 0} ∩ ({s | ‖s‖ ≤ n} ∩ {s | 1 / ((n : ℝ) + 1) ≤ ‖s‖}))
    · have h2 : k ∈ {s | wr ρ σ s < 0 ∧ s ≠ 0} := ⟨h.1, (hL n).ne h⟩
      simp only [ind, h, h2, Set.indicator_of_mem, mul_one]
    · simp only [ind, h, not_false_eq_true, Set.indicator_of_notMem, zero_mul]

/-! ### The open annulus -/
section ann
variable [ErgodicVAdd ℂ Ω P]

/-- `w ≥ 1/(n+1)` -/
def An (ρ σ : ℝ) (n : ℕ) : Set ℂ := {s | 1 / ((n : ℝ) + 1) ≤ wr ρ σ s}
lemma An_meas (ρ σ : ℝ) (n : ℕ) : MeasurableSet (An ρ σ n) := measurableSet_le measurable_const (wr_cont ρ σ).measurable
lemma Apos_meas (ρ σ : ℝ) : MeasurableSet (Apos ρ σ) := measurableSet_lt measurable_const (wr_cont ρ σ).measurable
lemma An_sub {n : ℕ} {s : ℂ} (h : s ∈ An ρ σ n) : s ∈ Apos ρ σ :=
  lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) h
lemma An_ev {s : ℂ} (h : s ∈ Apos ρ σ) : ∀ᶠ n : ℕ in atTop, s ∈ An ρ σ n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / wr ρ σ s)
  have hp : (0 : ℝ) < wr ρ σ s := h
  filter_upwards [eventually_ge_atTop n] with m hm
  show 1 / ((m : ℝ) + 1) ≤ wr ρ σ s
  rw [div_le_iff₀ hp] at hn
  rw [div_le_iff₀ (by positivity)]
  have : (n : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- `1/(2√w)` -/
noncomputable def rn (ρ σ : ℝ) (A : Set ℂ) (s : ℂ) : ℂ := ind A s / (2 * rt ρ σ s)
lemma rn_meas {A : Set ℂ} (hA : MeasurableSet A) : Measurable (rn ρ σ A) := (ind_bmu hA).1.div ((rt_meas ρ σ).const_mul 2)
lemma rt_ne {s : ℂ} (h : s ∈ Apos ρ σ) : rt ρ σ s ≠ 0 := by
  intro h0
  have h1 := rt_sq ρ σ s
  rw [h0, zero_pow two_ne_zero] at h1
  have h2 : (0 : ℝ) = wr ρ σ s := by exact_mod_cast h1
  exact absurd h2 (ne_of_lt h)
lemma rn_bmu (n : ℕ) : Bmu (rn ρ σ (An ρ σ n)) := by
  refine ⟨rn_meas (An_meas ρ σ n), √((n : ℝ) + 1), fun s => ?_⟩
  by_cases h : s ∈ An ρ σ n
  · refine Real.le_sqrt_of_sq_le ?_
    have h1 : 1 / ((n : ℝ) + 1) ≤ wr ρ σ s := h
    have hp : 0 < wr ρ σ s := An_sub h
    simp only [rn, ind, h, Set.indicator_of_mem]
    rw [norm_div, norm_one, norm_mul, div_pow, mul_pow, rt_norm_sq, abs_of_pos hp, Complex.norm_ofNat]
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    nlinarith
  · simp only [rn, ind, h, not_false_eq_true, Set.indicator_of_notMem, zero_div, norm_zero]; positivity

variable (hρ : 0 < ρ) (hσ : 0 < σ) (hb : (R4 P).Helm ρ b) (hc : (R4 P).Helm σ c)
include hρ hσ hb hc

/-- the law of `Y` on the open annulus -/
lemma Y_law (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (y z : ℂ) : Ys ρ σ (Apos ρ σ) ε ((R4 P).U y b) ((R4 P).U z c) = (R2 P).sp (Ys ρ σ (Apos ρ σ) ε b c) (eS ρ σ ε y z) := by
  have a := Apos_adm hρ hσ
  have hε' : (ε : ℂ) ^ 2 = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  rw [Ys_U a hε' hb hc y z]
  have n1 : Bmu fun k => cexp (ind (Apos ρ σ) k * (KK ρ σ ε y k + LLs ρ σ ε z k)) := by
    have := ((a.kbmu (eps_norm hε') y).add (a.lbmu (eps_norm hε') z)).exp 1
    simpa only [ofReal_one, one_mul, ← mul_add] using this
  refine sp_congr_on a.meas (Ys_ind a ε b c) (n1.memLp _) fun k hk => ?_
  have hk' : 0 < wr ρ σ k := hk
  rw [← KKLL (ε := ε) hk'.le]
  simp only [ind, hk, Set.indicator_of_mem, one_mul]

lemma shp_n (n : ℕ) : Shp ρ σ b c (An ρ σ n) ((R2 P).sp (Ys ρ σ (Apos ρ σ) (1 : ℝ) b c) (rn ρ σ (An ρ σ n))) ((R2 P).sp (Ys ρ σ (Apos ρ σ) (-1 : ℝ) b c) (rn ρ σ (An ρ σ n))) := by
  have a := Apos_adm hρ hσ
  refine ⟨fun y z => ?_, ?_⟩
  · have h1 := Y_law hρ hσ hb hc 1 (Or.inl rfl) y z
    have h2 := Y_law hρ hσ hb hc (-1) (Or.inr rfl) y z
    have e : ∀ ε : ℝ, (R2 P).sp ((R2 P).sp (Ys ρ σ (Apos ρ σ) ε b c) (rn ρ σ (An ρ σ n))) (eS ρ σ ε y z) = (R2 P).sp ((R2 P).sp (Ys ρ σ (Apos ρ σ) ε b c) (eS ρ σ ε y z)) (rn ρ σ (An ρ σ n)) := by
      intro ε
      rw [sp_mmul (rn_bmu n) (eS_bmu ρ σ ε y z), sp_mmul (eS_bmu ρ σ ε y z) (rn_bmu n)]; congr 1; funext k; ring
    rw [e, e, ← h1, ← h2, ← sp_vadd _ (rn_bmu n)]
    have h3 : Ys ρ σ (Apos ρ σ) (1 : ℝ) ((R4 P).U y b) ((R4 P).U z c) + Ys ρ σ (Apos ρ σ) (-1 : ℝ) ((R4 P).U y b) ((R4 P).U z c)
        = (2 : ℂ) • (R2 P).sp (mul4 P ((R4 P).U y b) ((R4 P).U z c)) fun k => ind (Apos ρ σ) k * rt ρ σ k := by
      rw [Ys, Ys]; push_cast; module
    rw [h3, sp_vsmul _ (rn_bmu n), sp_mmul a.locr.bmu (rn_bmu n), ← sp_msmul ((rn_bmu n).mul a.locr.bmu)]
    congr 1; funext k
    by_cases h : k ∈ An ρ σ n
    · have h4 := rt_ne (An_sub h)
      simp only [rn, ind, h, An_sub h, Set.indicator_of_mem]; field_simp
    · simp only [rn, ind, h, not_false_eq_true, Set.indicator_of_notMem, zero_div, zero_mul, mul_zero]
  · have h1 := sp_ind_sp (R := R2 P) a.meas (Ys_ind a (-1 : ℝ) b c) ((rn_bmu (ρ := ρ) (σ := σ) n).memLp _)
    exact ae_mem_of_ind a.meas h1

lemma rn_memLp (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : MemLp (rn ρ σ (Apos ρ σ)) 2 ((R2 P).spec (Ys ρ σ (Apos ρ σ) ε b c)) := by
  set μ := ((R2 P).spec (incl P b)).prod ((R2 P).spec (incl P c)) with hμ
  have bd : ∀ n : ℕ, eLpNorm (rn ρ σ (An ρ σ n)) 2 ((R2 P).spec (Ys ρ σ (Apos ρ σ) ε b c)) ^ 2 ≤ μ Set.univ := by
    intro n
    have h := lift_le (An_meas ρ σ n) (shp_n hρ hσ hb hc n) 
    have h1 := h Set.univ
    rw [Measure.add_apply, Measure.map_apply (ps_meas ρ σ 1) MeasurableSet.univ, Measure.map_apply (ps_meas ρ σ (-1)) MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ] at h1
    have h2 : ∀ ε : ℝ, (R2 P).spec ((R2 P).sp (Ys ρ σ (Apos ρ σ) ε b c) (rn ρ σ (An ρ σ n))) Set.univ = eLpNorm (rn ρ σ (An ρ σ n)) 2 ((R2 P).spec (Ys ρ σ (Apos ρ σ) ε b c)) ^ 2 := by
      intro ε
      rw [(R2 P).spec_sp ((rn_bmu n).memLp _), withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lint2 ((rn_bmu n).memLp _).aestronglyMeasurable]
      refine lintegral_congr fun k => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [h2, h2] at h1
    rcases hε with h3 | h3 <;> rw [h3]
    · exact le_self_add.trans h1
    · exact le_add_self.trans h1
  have h1 : eLpNorm (rn ρ σ (Apos ρ σ)) 2 ((R2 P).spec (Ys ρ σ (Apos ρ σ) ε b c)) ≤ (μ Set.univ) ^ (1 / 2 : ℝ) := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n : ℕ => rn ρ σ (An ρ σ n)) (fun n => (rn_bmu n).1.aestronglyMeasurable) _ (rn_meas (Apos_meas ρ σ)).aestronglyMeasurable (Eventually.of_forall fun k => ?_)).trans ?_
    · by_cases h : k ∈ Apos ρ σ
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [An_ev h] with n hn
        simp only [rn, ind, h, hn, Set.indicator_of_mem]
      · refine tendsto_const_nhds.congr fun n => ?_
        have : k ∉ An ρ σ n := fun h' => h (An_sub h')
        simp only [rn, ind, h, this, not_false_eq_true, Set.indicator_of_notMem]
    · refine liminf_le_of_le (by isBoundedDefault) fun x hx => ?_
      obtain ⟨n, hn⟩ := hx.exists
      refine hn.trans ?_
      have := ENNReal.rpow_le_rpow (bd n) (show (0:ℝ) ≤ 1 / 2 by norm_num)
      rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at this
  exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 (h1.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)))

/-- the part of the product on the sheet `ε` over the open annulus -/
noncomputable def Ws (ρ σ ε : ℝ) (b c : Lp ℂ 4 P) : Lp ℂ 2 P := (R2 P).sp (Ys ρ σ (Apos ρ σ) ε b c) (rn ρ σ (Apos ρ σ))

lemma Ws_ind (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : (R2 P).sp (Ws ρ σ ε b c) (ind (Apos ρ σ)) = Ws ρ σ ε b c :=
  sp_ind_sp (Apos_meas ρ σ) (Ys_ind (Apos_adm hρ hσ) ε b c) (rn_memLp hρ hσ hb hc ε hε)

lemma Ws_law (y z : ℂ) : (R2 P).sp (mul4 P ((R4 P).U y b) ((R4 P).U z c)) (ind (Apos ρ σ)) = (R2 P).sp (Ws ρ σ 1 b c) (eS ρ σ 1 y z) + (R2 P).sp (Ws ρ σ (-1) b c) (eS ρ σ (-1) y z) := by
  have bA := ind_bmu (Apos_meas ρ σ)
  have bn := fun n => ind_bmu (An_meas ρ σ n)
  have w := fun ε hε => Ws_ind (b := b) (c := c) hρ hσ hb hc ε hε
  have e1 : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → (R2 P).sp ((R2 P).sp (Ws ρ σ ε b c) (eS ρ σ ε y z)) (ind (Apos ρ σ)) = (R2 P).sp (Ws ρ σ ε b c) (eS ρ σ ε y z) := fun ε hε =>
    sp_ind_sp (Apos_meas ρ σ) (w ε hε) ((eS_bmu ρ σ ε y z).memLp _)
  have e2 : ∀ (n : ℕ) (ε : ℝ), ε = 1 ∨ ε = -1 → (R2 P).sp ((R2 P).sp (Ws ρ σ ε b c) (eS ρ σ ε y z)) (ind (An ρ σ n)) = (R2 P).sp ((R2 P).sp (Ys ρ σ (Apos ρ σ) ε b c) (rn ρ σ (An ρ σ n))) (eS ρ σ ε y z) := by
    intro n ε hε
    have h1 : (R2 P).sp (Ws ρ σ ε b c) (ind (An ρ σ n)) = (R2 P).sp (Ys ρ σ (Apos ρ σ) ε b c) (rn ρ σ (An ρ σ n)) := by
      rw [Ws, (R2 P).sp_sp (rn_memLp hρ hσ hb hc ε hε) (bn n)]
      congr 1; funext k
      by_cases h : k ∈ An ρ σ n
      · simp only [rn, ind, h, An_sub h, Set.indicator_of_mem, one_mul]
      · simp only [rn, ind, h, not_false_eq_true, Set.indicator_of_notMem, zero_mul, zero_div]
    rw [← h1, sp_mmul (eS_bmu ρ σ ε y z) (bn n), sp_mmul (bn n) (eS_bmu ρ σ ε y z)]; congr 1; funext k; ring
  rw [← sub_eq_zero]
  refine zero_of_loc (R := R2 P) (Apos_meas ρ σ) (An_meas ρ σ) (fun k hk => (An_ev hk).exists) ?_ fun n => ?_
  · rw [sp_vsub bA, sp_vadd _ bA, e1 1 (Or.inl rfl), e1 (-1) (Or.inr rfl), sp_mmul bA bA]
    congr 2; funext k; exact ind_sq _ k
  · rw [sp_vsub (bn n), sp_vadd _ (bn n), e2 n 1 (Or.inl rfl), e2 n (-1) (Or.inr rfl), ← (shp_n hρ hσ hb hc n).law y z, sp_mmul bA (bn n), sub_eq_zero]
    congr 1; funext k
    by_cases h : k ∈ An ρ σ n
    · simp only [ind, h, An_sub h, Set.indicator_of_mem, one_mul]
    · simp only [ind, h, not_false_eq_true, Set.indicator_of_notMem, zero_mul]

/-- **the two sheets.** Away from the frequency `0` the product `(U_y b)(U_z c)` is the sum of two vectors, on which
the translations act by `exp i(k·y + l·z)`, where `(k,l) = (k(s), l(s))` is the point over `s` of the sheet. -/
theorem exists_sheets : ∃ w₁ w₂ : Lp ℂ 2 P, Shp ρ σ b c {0}ᶜ w₁ w₂ ∧ (R2 P).sp w₁ (ind {0}ᶜ) = w₁ ∧ (R2 P).sp w₂ (ind {0}ᶜ) = w₂ := by
  have mA := Apos_meas ρ σ
  have aF := Afold_low hρ hσ
  have mN : MeasurableSet {s : ℂ | wr ρ σ s < 0 ∧ s ≠ 0} := (measurableSet_lt (wr_cont ρ σ).measurable measurable_const).inter (measurableSet_singleton (0 : ℂ)).compl
  have m0 : MeasurableSet ({0}ᶜ : Set ℂ) := (measurableSet_singleton (0 : ℂ)).compl
  have hs : ind ({0}ᶜ : Set ℂ) = fun k => ind (Apos ρ σ) k + (ind (Afold ρ σ) k + ind {s : ℂ | wr ρ σ s < 0 ∧ s ≠ 0} k) := by
    funext k
    by_cases h0 : k = 0
    · have h1 : k ∉ Apos ρ σ := by
        rw [h0]; intro h; have : (0 : ℝ) < wr ρ σ 0 := h; linarith [wr_zero_le ρ σ]
      have h2 : k ∉ Afold ρ σ := fun h => h.2 h0
      have h3 : k ∉ {s : ℂ | wr ρ σ s < 0 ∧ s ≠ 0} := fun h => h.2 h0
      have h4 : k ∉ ({0}ᶜ : Set ℂ) := fun h => h h0
      simp only [ind, h1, h2, h3, h4, not_false_eq_true, Set.indicator_of_notMem, add_zero]
    · have h4 : k ∈ ({0}ᶜ : Set ℂ) := h0
      rcases lt_trichotomy (wr ρ σ k) 0 with h | h | h
      · have h1 : k ∉ Apos ρ σ := fun h' => absurd h (not_lt.2 (le_of_lt h'))
        have h2 : k ∉ Afold ρ σ := fun h' => h.ne h'.1
        have h3 : k ∈ {s : ℂ | wr ρ σ s < 0 ∧ s ≠ 0} := ⟨h, h0⟩
        simp only [ind, h1, h2, h3, h4, not_false_eq_true, Set.indicator_of_notMem, Set.indicator_of_mem, zero_add]
      · have h1 : k ∉ Apos ρ σ := fun h' => absurd h (ne_of_gt h')
        have h2 : k ∈ Afold ρ σ := ⟨h, h0⟩
        have h3 : k ∉ {s : ℂ | wr ρ σ s < 0 ∧ s ≠ 0} := fun h' => h'.1.ne h
        simp only [ind, h1, h2, h3, h4, not_false_eq_true, Set.indicator_of_notMem, Set.indicator_of_mem, zero_add, add_zero]
      · have h1 : k ∈ Apos ρ σ := h
        have h2 : k ∉ Afold ρ σ := fun h' => h.ne' h'.1
        have h3 : k ∉ {s : ℂ | wr ρ σ s < 0 ∧ s ≠ 0} := fun h' => absurd h (not_lt.2 h'.1.le)
        simp only [ind, h1, h2, h3, h4, not_false_eq_true, Set.indicator_of_notMem, Set.indicator_of_mem, add_zero]
  have hW := fun ε hε => Ws_ind (b := b) (c := c) hρ hσ hb hc ε hε
  have up : ∀ {A : Set ℂ} {f : Lp ℂ 2 P}, MeasurableSet A → (∀ k ∈ A, k ≠ 0) → (R2 P).sp f (ind A) = f → (R2 P).sp f (ind {0}ᶜ) = f := by
    intro A f hA h h1
    refine ind_of_ae_mem m0 ?_
    filter_upwards [ae_mem_of_ind hA h1] with k hk
    exact h k hk
  have hp0 : ∀ k ∈ Apos ρ σ, k ≠ 0 := fun k hk => (Apos_adm hρ hσ).ne k hk
  have hF : (R2 P).sp ((R2 P).sp (mul4 P b c) (ind (Afold ρ σ))) (ind (Afold ρ σ)) = (R2 P).sp (mul4 P b c) (ind (Afold ρ σ)) := by
    rw [sp_mmul (ind_bmu aF.meas) (ind_bmu aF.meas)]; congr 1; funext k; exact ind_sq _ k
  refine ⟨Ws ρ σ 1 b c + (R2 P).sp (mul4 P b c) (ind (Afold ρ σ)), Ws ρ σ (-1) b c, ⟨fun y z => ?_, ?_⟩, ?_, ?_⟩
  · rw [hs, sp_madd (ind_bmu mA) ((ind_bmu aF.meas).add (ind_bmu mN)), sp_madd (ind_bmu aF.meas) (ind_bmu mN), Ws_law hρ hσ hb hc y z,
      fold_U aF (fun k hk => hk.1) hb hc y z, neg_zero' (hb.U y) (hc.U z), sp_vadd _ (eS_bmu ρ σ 1 y z)]
    abel
  · exact ae_mem_of_ind mA (hW (-1) (Or.inr rfl))
  · rw [sp_vadd _ (ind_bmu m0), up mA hp0 (hW 1 (Or.inl rfl)), up aF.meas (fun k hk => hk.2) hF]
  · exact up mA hp0 (hW (-1) (Or.inr rfl))
end ann
end
end Dodecagonal
