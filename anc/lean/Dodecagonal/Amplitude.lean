import Dodecagonal.Triads

/-! # Amplitudes of an ergodic field at a generic point -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

variable (P) in
/-- bounded eigenfunctions -/
structure IsEig (k : ℂ) (g : Ω → ℂ) : Prop where
  meas : AEStronglyMeasurable g P
  bdd : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖g ω‖ ≤ C
  eig : ∀ x : ℂ, ∀ᵐ ω ∂P, g (x +ᵥ ω) = (starRingEnd ℂ) (chr k x) * g ω

namespace IsEig
variable {k l : ℂ} {g h : Ω → ℂ}

lemma integrable (hg : IsEig P k g) : Integrable g P := by
  obtain ⟨C, hC⟩ := hg.bdd
  exact Integrable.of_bound (C := C) hg.meas hC

lemma mul (hg : IsEig P k g) (hh : IsEig P l h) : IsEig P (k + l) (fun ω => g ω * h ω) := by
  refine ⟨hg.meas.mul hh.meas, ?_, fun x => ?_⟩
  · obtain ⟨C, hC⟩ := hg.bdd
    obtain ⟨D, hD⟩ := hh.bdd
    refine ⟨C * D, ?_⟩
    filter_upwards [hC, hD] with ω h1 h2
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  · filter_upwards [hg.eig x, hh.eig x] with ω h1 h2
    rw [h1, h2, chr_add_left, map_mul]; ring

lemma integral_zero (hg : IsEig P k g) (hk : k ≠ 0) : ∫ ω, g ω ∂P = 0 := by
  have h1 : ∀ x : ℂ, ∫ ω, g ω ∂P = (starRingEnd ℂ) (chr k x) * ∫ ω, g ω ∂P := by
    intro x
    have e := (mp_vadd P x).map_eq
    have h2 : ∫ ω, g ω ∂P = ∫ ω, g (x +ᵥ ω) ∂P := by
      conv_lhs => rw [← e]
      exact integral_map (mp_vadd P x).measurable.aemeasurable (by rw [e]; exact hg.meas)
    conv_lhs => rw [h2]
    rw [integral_congr_ae (hg.eig x), integral_const_mul]
  by_contra h0
  -- take a point where the character is `-1`
  have hk2 : (0:ℝ) < ‖k‖ ^ 2 := by positivity
  have h3 := h1 (((Real.pi / ‖k‖ ^ 2 : ℝ) : ℂ) * k)
  have h4 : (starRingEnd ℂ) (chr k (((Real.pi / ‖k‖ ^ 2 : ℝ) : ℂ) * k)) = -1 := by
    rw [Rep.conj_chr]
    have : ⟪k, ((Real.pi / ‖k‖ ^ 2 : ℝ) : ℂ) * k⟫_ℝ = Real.pi := by
      rw [← Complex.real_smul, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    rw [this, Complex.exp_pi_mul_I]
  rw [h4] at h3
  apply h0
  have : (2:ℂ) * ∫ ω, g ω ∂P = 0 := by linear_combination h3
  simpa using this

lemma const [ErgodicVAdd ℂ Ω P] (hg : IsEig P 0 g) : ∀ᵐ ω ∂P, g ω = ∫ ω, g ω ∂P := by
  obtain ⟨c, hc⟩ := const_of_invariant (P := P) hg.meas fun x => by
    filter_upwards [hg.eig x] with ω h
    rw [h, chr_zero_left]; simp
  filter_upwards [hc] with ω h
  rw [h, integral_congr_ae hc]; simp

end IsEig

section ergodic
variable [ErgodicVAdd ℂ Ω P]

lemma at4_isEig (k : ℂ) (f : Lp ℂ 4 P) : IsEig P k (at4 k f) := by
  have h1 : incl P (at4 k f) ∈ (R2 P).eig k := incl_eig.2 (at4_mem k f)
  refine ⟨Lp.aestronglyMeasurable _, ⟨‖incl P (at4 k f)‖, ?_⟩, fun x => ?_⟩
  · filter_upwards [eig_norm_const h1, incl_coe (at4 k f)] with ω h2 h3
    rw [← h3, h2]
  · filter_upwards [eig_ae h1 x, incl_coe (at4 k f), ae_shift P x (incl_coe (at4 k f))] with ω h2 h3 h4
    rw [← h3, ← h4, h2]

/-- the set of atoms -/
def atoms (f : Lp ℂ 4 P) : Set ℂ := {k | at4 k f ≠ 0}

lemma sum_atoms_le (f : Lp ℂ 4 P) (S : Finset ℂ) :
    ∑ k ∈ S, ‖incl P (at4 k f)‖ ^ 2 ≤ ‖incl P f‖ ^ 2 := by
  have h1 : ∀ k, ‖incl P (at4 k f)‖ ^ 2 = ((R2 P).spec (incl P f)).real {k} := fun k => by
    rw [incl_at4, Rep.norm_atom_sq]
  simp only [h1]
  rw [← (R2 P).spec_univ (incl P f), sum_measureReal_singleton]
  exact measureReal_mono (Set.subset_univ _)

lemma summable_atoms (f : Lp ℂ 4 P) : Summable fun k => ‖incl P (at4 k f)‖ ^ 2 :=
  summable_of_sum_le (fun _ => by positivity) (sum_atoms_le f)

lemma atoms_countable (f : Lp ℂ 4 P) : (atoms f).Countable := by
  refine (summable_atoms f).countable_support.mono fun k hk => ?_
  rw [Function.mem_support]
  refine pow_ne_zero 2 (norm_ne_zero_iff.2 fun h => hk ?_)
  exact incl_injective (h.trans (map_zero _).symm)

open Classical in
/-- The amplitudes of `f` at the point `ω`. -/
noncomputable def ampl (f : Lp ℂ 4 P) (ω : Ω) (k : ℂ) : ℂ := if at4 k f = 0 then 0 else at4 k f ω

/-- What we need to know about the amplitudes at a generic point. -/
structure IsAmp (f : Lp ℂ 4 P) (a : ℂ → ℂ) : Prop where
  norm : ∀ k, ‖a k‖ = ‖incl P (at4 k f)‖
  conj : star f = f → ∀ k, a (-k) = (starRingEnd ℂ) (a k)
  three : ∀ k l m, k + l + m = 0 → a k * a l * a m = ∫ ω, at4 k f ω * at4 l f ω * at4 m f ω ∂P
  four : ∀ k l m n, k + l + m + n = 0 →
    a k * a l * a m * a n = ∫ ω, at4 k f ω * at4 l f ω * at4 m f ω * at4 n f ω ∂P

lemma coe_zero_ae : ((0 : Lp ℂ 4 P) : Ω → ℂ) =ᵐ[P] 0 := Lp.coeFn_zero _ _ _

theorem ae_isAmp (f : Lp ℂ 4 P) : ∀ᵐ ω ∂P, IsAmp f (ampl f ω) := by
  have hA := atoms_countable f
  have h1 : ∀ᵐ ω ∂P, ∀ k ∈ atoms f, ‖at4 k f ω‖ = ‖incl P (at4 k f)‖ := by
    refine (ae_ball_iff hA).2 fun k _ => ?_
    filter_upwards [eig_norm_const (incl_eig.2 (at4_mem k f)), incl_coe (at4 k f)] with ω h2 h3
    rw [← h3, h2]
  have h2 : ∀ᵐ ω ∂P, ∀ k ∈ atoms f, (star (at4 k f) : Lp ℂ 4 P) ω = (starRingEnd ℂ) (at4 k f ω) :=
    (ae_ball_iff hA).2 fun k _ => star_coe _
  have h3 : ∀ᵐ ω ∂P, ∀ k ∈ atoms f, ∀ l ∈ atoms f, ∀ m ∈ atoms f, k + l + m = 0 →
      at4 k f ω * at4 l f ω * at4 m f ω = ∫ ω, at4 k f ω * at4 l f ω * at4 m f ω ∂P := by
    refine (ae_ball_iff hA).2 fun k _ => (ae_ball_iff hA).2 fun l _ => (ae_ball_iff hA).2 fun m _ => ?_
    by_cases h : k + l + m = 0
    · have := ((at4_isEig k f).mul (at4_isEig l f)).mul (at4_isEig m f)
      rw [h] at this
      filter_upwards [this.const] with ω h1 _ using h1
    · exact Eventually.of_forall fun ω h' => absurd h' h
  have h4 : ∀ᵐ ω ∂P, ∀ k ∈ atoms f, ∀ l ∈ atoms f, ∀ m ∈ atoms f, ∀ n ∈ atoms f, k + l + m + n = 0 →
      at4 k f ω * at4 l f ω * at4 m f ω * at4 n f ω
        = ∫ ω, at4 k f ω * at4 l f ω * at4 m f ω * at4 n f ω ∂P := by
    refine (ae_ball_iff hA).2 fun k _ => (ae_ball_iff hA).2 fun l _ => (ae_ball_iff hA).2 fun m _ =>
      (ae_ball_iff hA).2 fun n _ => ?_
    by_cases h : k + l + m + n = 0
    · have := (((at4_isEig k f).mul (at4_isEig l f)).mul (at4_isEig m f)).mul (at4_isEig n f)
      rw [h] at this
      filter_upwards [this.const] with ω h1 _ using h1
    · exact Eventually.of_forall fun ω h' => absurd h' h
  filter_upwards [h1, h2, h3, h4] with ω h1 h2 h3 h4
  have z : ∀ k, at4 k f = 0 → ampl f ω k = 0 := fun k h => if_pos h
  have nz : ∀ k, at4 k f ≠ 0 → ampl f ω k = at4 k f ω := fun k h => if_neg h
  have ae0 : ∀ k, at4 k f = 0 → at4 k f =ᵐ[P] 0 := fun k h => by rw [h]; exact coe_zero_ae
  refine ⟨fun k => ?_, fun hf k => ?_, fun k l m hs => ?_, fun k l m n hs => ?_⟩
  · by_cases h : at4 k f = 0
    · rw [z k h, h, map_zero, norm_zero, norm_zero]
    · rw [nz k h]; exact h1 k h
  · have e : at4 (-k) f = star (at4 k f) := by conv_lhs => rw [← hf, at4_star]
    by_cases h : at4 k f = 0
    · have h' : at4 (-k) f = 0 := by
        rw [e, h]
        apply Lp.ext
        filter_upwards [star_coe (0 : Lp ℂ 4 P), coe_zero_ae (P := P)] with ω h1 h2
        rw [h1, h2]; simp
      rw [z k h, z _ h', map_zero]
    · have h' : at4 (-k) f ≠ 0 := by
        intro h0
        rw [e] at h0
        apply h
        rw [← norm_eq_zero, ← norm_star4, h0, norm_zero]
      rw [nz k h, nz _ h', e]; exact h2 k h
  · by_cases hk : at4 k f = 0
    · rw [z k hk, zero_mul, zero_mul, integral_congr_ae (g := 0)]
      · simp
      · filter_upwards [ae0 k hk] with ω h; rw [h]; simp
    by_cases hl : at4 l f = 0
    · rw [z l hl, mul_zero, zero_mul, integral_congr_ae (g := 0)]
      · simp
      · filter_upwards [ae0 l hl] with ω h; rw [h]; simp
    by_cases hm : at4 m f = 0
    · rw [z m hm, mul_zero, integral_congr_ae (g := 0)]
      · simp
      · filter_upwards [ae0 m hm] with ω h; rw [h]; simp
    rw [nz k hk, nz l hl, nz m hm]; exact h3 k hk l hl m hm hs
  · by_cases hk : at4 k f = 0
    · rw [z k hk, zero_mul, zero_mul, zero_mul, integral_congr_ae (g := 0)]
      · simp
      · filter_upwards [ae0 k hk] with ω h; rw [h]; simp
    by_cases hl : at4 l f = 0
    · rw [z l hl, mul_zero, zero_mul, zero_mul, integral_congr_ae (g := 0)]
      · simp
      · filter_upwards [ae0 l hl] with ω h; rw [h]; simp
    by_cases hm : at4 m f = 0
    · rw [z m hm, mul_zero, zero_mul, integral_congr_ae (g := 0)]
      · simp
      · filter_upwards [ae0 m hm] with ω h; rw [h]; simp
    by_cases hn : at4 n f = 0
    · rw [z n hn, mul_zero, integral_congr_ae (g := 0)]
      · simp
      · filter_upwards [ae0 n hn] with ω h; rw [h]; simp
    rw [nz k hk, nz l hl, nz m hm, nz n hn]; exact h4 k hk l hl m hm n hn hs

end ergodic
end Dodecagonal
