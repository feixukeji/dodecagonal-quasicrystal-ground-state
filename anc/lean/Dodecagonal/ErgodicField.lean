import Dodecagonal.Quartic

/-! # Ergodic fields with wave vectors on the two circles satisfy the star bounds -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- The radii of the two circles. -/
noncomputable def rad (i : Bool) : ℝ := if i then q else 1

lemma rad_pos (i : Bool) : 0 < rad i := by cases i <;> simp [rad, q_pos]

lemma mem_K_iff {k : ℂ} : k ∈ Kset ↔ ∃ i, ‖k‖ = rad i := by simp [Kset, rad, or_comm]

/-- All triangles with sides in `{1, q}` are nondegenerate. -/
lemma exists_sigma (i j m : Bool) : ∃ σ : ℝ, σ ^ 2 * (rad j ^ 2 * rad m ^ 2 -
    ((rad j ^ 2 + rad m ^ 2 - rad i ^ 2) / 2) ^ 2) = 1 := by
  have h : 0 < rad j ^ 2 * rad m ^ 2 - ((rad j ^ 2 + rad m ^ 2 - rad i ^ 2) / 2) ^ 2 := by
    have h3 := sqrt3_sq
    have h4 := sqrt3_gt
    have h5 := sqrt3_lt
    cases i <;> cases j <;> cases m <;> simp only [rad, Bool.false_eq_true, if_true, if_false, q_sq, Q] <;>
      nlinarith
  refine ⟨(Real.sqrt (rad j ^ 2 * rad m ^ 2 - ((rad j ^ 2 + rad m ^ 2 - rad i ^ 2) / 2) ^ 2))⁻¹, ?_⟩
  rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

lemma neg_mem_K_iff {k : ℂ} : -k ∈ Kset ↔ k ∈ Kset := by simp only [Kset, Set.mem_setOf_eq, norm_neg]

lemma expand3 (A B C : Bool → Lp ℂ 4 P) : ⟪incl P (∑ i, A i), mul4 P (∑ j, B j) (∑ m, C m)⟫_ℂ
    = ∑ i, ∑ j, ∑ m, ⟪incl P (A i), mul4 P (B j) (C m)⟫_ℂ := by
  simp only [Fintype.sum_bool, map_add, inner_add_left, _root_.add_apply, inner_add_right]
  ring

lemma expand2 (A C : Bool → Lp ℂ 4 P) (b : Lp ℂ 4 P) : ⟪incl P (∑ i, A i), mul4 P b (∑ m, C m)⟫_ℂ
    = ∑ i, ∑ m, ⟪incl P (A i), mul4 P b (C m)⟫_ℂ := by
  simp only [Fintype.sum_bool, map_add, inner_add_left, inner_add_right]
  ring

variable (P) in
/-- A real field which is a sum of a solution of `Δg = -g` and a solution of `Δg = -q² g`. -/
structure KField (f : Lp ℂ 4 P) (g : Bool → Lp ℂ 4 P) : Prop where
  real : star f = f
  sum : f = ∑ i, g i
  helm : ∀ i, (R4 P).Helm (rad i) (g i)

namespace KField
variable [ErgodicVAdd ℂ Ω P] {f : Lp ℂ 4 P} {g : Bool → Lp ℂ 4 P} (h : KField P f g)
include h

lemma at4_g (i : Bool) (k : ℂ) : at4 k (g i) = if ‖k‖ = rad i then at4 k f else 0 := by
  split_ifs with hk
  · rw [h.sum, at4_sum, Finset.sum_eq_single i]
    · intro j _ hj
      refine at4_off (rad_pos j).le (h.helm j) fun h1 => hj ?_
      rw [hk] at h1
      cases i <;> cases j <;> simp_all [rad, q_ne_one, q_ne_one.symm]
    · simp
  · exact at4_off (rad_pos i).le (h.helm i) hk

lemma at4_K {k : ℂ} (hk : k ∉ Kset) : at4 k f = 0 := by
  rw [h.sum, at4_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h.at4_g, if_neg fun h1 => hk (mem_K_iff.2 ⟨i, h1⟩)]

lemma norm_g_le (i : Bool) (k : ℂ) : ‖incl P (at4 k (g i))‖ ≤ ‖incl P (at4 k f)‖ := by
  rw [h.at4_g]; split_ifs
  · exact le_rfl
  · rw [map_zero, norm_zero]; exact norm_nonneg _

/-- Finitely many atoms approximate the cubic moment. -/
lemma cubic_approx : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℂ) (δ : ℝ), 0 ≤ δ →
    (∀ k, k ∉ S → ‖incl P (at4 k f)‖ ≤ δ) →
    ‖⟪incl P f, mul4 P f f⟫_ℂ - ∑ k ∈ S, ⟪incl P f, mul4 P (at4 k f) f⟫_ℂ‖ ≤ C * δ := by
  refine ⟨∑ i, ∑ j : Bool, ∑ m, 2 * ‖incl P (g i)‖ * ‖incl P (g m)‖, by positivity, fun S δ hδ0 hδ => ?_⟩
  have e1 : ⟪incl P f, mul4 P f f⟫_ℂ = ∑ i, ∑ j, ∑ m, ⟪incl P (g i), mul4 P (g j) (g m)⟫_ℂ := by
    rw [← expand3, ← h.sum]
  have e2 : ∀ k, ⟪incl P f, mul4 P (at4 k f) f⟫_ℂ
      = ∑ i, ∑ j, ∑ m, ⟪incl P (g i), mul4 P (at4 k (g j)) (g m)⟫_ℂ := by
    intro k
    rw [← expand3, ← at4_sum, ← h.sum]
  have e3 : ∑ k ∈ S, ⟪incl P f, mul4 P (at4 k f) f⟫_ℂ
      = ∑ i, ∑ j, ∑ m, ∑ k ∈ S, ⟪incl P (g i), mul4 P (at4 k (g j)) (g m)⟫_ℂ := by
    simp only [e2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  rw [e1, e3]
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)))
  obtain ⟨σ, hσ⟩ := exists_sigma i j m
  exact corr_approx (h.helm i) (h.helm j) (h.helm m) (rad_pos j) rfl hσ S hδ0
    fun k hk => (h.norm_g_le j k).trans (hδ k hk)

/-- the cubic contribution of one atom -/
lemma cubic_atom {k : ℂ} (hk : k ∈ Kset) (F : Finset ℂ) (hF : ∀ l ∈ Kset, k + l ∈ Kset → l ∈ F) :
    ⟪incl P f, mul4 P (at4 k f) f⟫_ℂ = ∑ l ∈ F, ⟪incl P f, mul4 P (at4 k f) (at4 l f)⟫_ℂ := by
  obtain ⟨j, hj⟩ := mem_K_iff.1 hk
  have e1 : ⟪incl P f, mul4 P (at4 k f) f⟫_ℂ = ∑ i, ∑ m, ⟪incl P (g i), mul4 P (at4 k f) (g m)⟫_ℂ := by
    rw [← expand2, ← h.sum]
  have e2 : ∀ l, ⟪incl P f, mul4 P (at4 k f) (at4 l f)⟫_ℂ
      = ∑ i, ∑ m, ⟪incl P (g i), mul4 P (at4 k f) (at4 l (g m))⟫_ℂ := by
    intro l
    rw [← expand2, ← at4_sum, ← h.sum]
  rw [e1]
  simp only [e2]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  symm
  obtain ⟨σ, hσ⟩ := exists_sigma i j m
  exact corr_eig_sum (h.helm i) (at4_mem k f) hj (h.helm m) (rad_pos i).le (rad_pos j) (rad_pos m).le rfl hσ F
    fun l h1 h2 => hF l (mem_K_iff.2 ⟨m, h1⟩) (mem_K_iff.2 ⟨i, h2⟩)

/-- the triple moments of atoms -/
lemma triple {a : ℂ → ℂ} (ha : IsAmp f a) (k l : ℂ) :
    ⟪incl P f, mul4 P (at4 k f) (at4 l f)⟫_ℂ = a k * a l * a (-(k + l)) := by
  have hm : mul4 P (at4 k f) (at4 l f) ∈ (R2 P).eig (k + l) := mul4_eig (at4_mem k f) (at4_mem l f)
  have e1 : ⟪incl P f, mul4 P (at4 k f) (at4 l f)⟫_ℂ
      = ⟪incl P (at4 (k + l) f), mul4 P (at4 k f) (at4 l f)⟫_ℂ := by
    rw [incl_at4 (k + l), Rep.atom, Submodule.inner_starProjection_left_eq_right]
    congr 1; exact ((R2 P).atom_eq_self hm).symm
  rw [e1, inner2, ha.three k l (-(k + l)) (by ring)]
  refine integral_congr_ae ?_
  have e2 : at4 (-(k + l)) f = star (at4 (k + l) f) := by rw [← at4_star, h.real]
  rw [e2]
  filter_upwards [incl_coe (at4 (k + l) f), mul4_coe (at4 k f) (at4 l f), star_coe (at4 (k + l) f)]
    with ω h1 h2 h3
  rw [h1, h2, h3]; ring

lemma amp_K {a : ℂ → ℂ} (ha : IsAmp f a) {k : ℂ} (hk : k ∉ Kset) : a k = 0 := by
  rw [← norm_eq_zero, ha.norm, h.at4_K hk, map_zero, norm_zero]

omit h in
lemma starSet_closed {u : StarI} {k l : ℂ} (hk : k ∈ starSet u) (hl : l ∈ Kset) (hkl : k + l ∈ Kset) :
    l ∈ starSet u ∧ -(k + l) ∈ starSet u := by
  rw [mem_starSet] at hk
  have h1 : -(k + l) ∈ Kset := neg_mem_K_iff.2 hkl
  have := rigid_ii hk.1 hl h1 (by ring)
  exact ⟨mem_starSet.2 ⟨hl, this.1.trans hk.2⟩, mem_starSet.2 ⟨h1, this.2.trans hk.2⟩⟩

lemma star_cubic {a : ℂ → ℂ} (ha : IsAmp f a) (u : StarI) :
    ∑ k ∈ starSet u, ⟪incl P f, mul4 P (at4 k f) f⟫_ℂ = M3 (starSet u) a := by
  unfold M3
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkK := (mem_starSet.1 hk).1
  rw [h.cubic_atom hkK (starSet u) fun l hl hkl => (starSet_closed hk hl hkl).1]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [h.triple ha]
  have e : ∀ m, k + l + m = 0 ↔ -(k + l) = m := fun m => by
    constructor
    · intro h; linear_combination -h
    · intro h; rw [← h]; ring
  simp only [e]
  rw [Finset.sum_ite_eq]
  split_ifs with h1
  · rfl
  · have : -(k + l) ∉ Kset := fun h2 => h1
      (starSet_closed hk (mem_starSet.1 hl).1 (neg_mem_K_iff.1 h2)).2
    rw [h.amp_K ha this, mul_zero]

omit h in
lemma starSet_disjoint {u v : StarI} (huv : u ≠ v) : Disjoint (starSet u) (starSet v) := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  exact huv (Subtype.ext ((mem_starSet.1 h1).2.symm.trans (mem_starSet.1 h2).2))

omit h in
open Classical in
lemma sum_biUnion {M : Type*} [AddCommMonoid M] (T : Finset StarI) (F : ℂ → M) :
    ∑ k ∈ T.biUnion starSet, F k = ∑ u ∈ T, ∑ k ∈ starSet u, F k :=
  Finset.sum_biUnion fun _ _ _ _ huv => starSet_disjoint huv

/-- The cubic moment is the sum over the stars. -/
lemma sum3 {a : ℂ → ℂ} (ha : IsAmp f a) :
    HasSum (fun u : StarI => M3 (starSet u) a) ⟪incl P f, mul4 P f f⟫_ℂ := by
  classical
  obtain ⟨C, hC, hb⟩ := h.cubic_approx
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  have hs := (summable_atoms f).tendsto_cofinite_zero.eventually (gt_mem_nhds (pow_pos hδ 2))
  rw [Filter.eventually_cofinite] at hs
  let S₀ := hs.toFinset
  refine ⟨S₀.attach.image (fun k => if hk : k.1 ∈ Kset then ⟨starIdx k.1, norm_starIdx hk⟩ else ⟨1, norm_one⟩),
    fun T hT => ?_⟩
  have h1 := hb (T.biUnion starSet) δ hδ.le fun k hk => by
    by_cases hk1 : k ∈ Kset
    · by_cases hk2 : k ∈ S₀
      · exfalso; apply hk
        refine Finset.mem_biUnion.2 ⟨⟨starIdx k, norm_starIdx hk1⟩, hT ?_, mem_starSet.2 ⟨hk1, rfl⟩⟩
        refine Finset.mem_image.2 ⟨⟨k, hk2⟩, Finset.mem_attach _ _, ?_⟩
        rw [dif_pos hk1]
      · have : ‖incl P (at4 k f)‖ ^ 2 < δ ^ 2 := by
          by_contra h3
          exact hk2 (hs.mem_toFinset.2 h3)
        exact (lt_of_pow_lt_pow_left₀ 2 hδ.le this).le
    · rw [h.at4_K hk1, map_zero, norm_zero]; exact hδ.le
  rw [sum_biUnion, Finset.sum_congr rfl fun u _ => h.star_cubic ha u] at h1
  rw [dist_comm, dist_eq_norm]
  refine h1.trans_lt ?_
  have : C * δ = ε * (C / (2 * (C + 1))) := by simp only [δ]; ring
  rw [this]
  have : C / (2 * (C + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

end KField
end Dodecagonal
