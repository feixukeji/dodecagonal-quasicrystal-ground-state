import Dodecagonal.ErgodicField

/-! # The star bounds for ergodic fields -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

section limits
variable {ι : Type*} {L : Filter ι} {b : ι → ℂ → ℂ} {a : ℂ → ℂ}

lemma tendsto_M2 (S : Finset ℂ) (h : ∀ k, Tendsto (fun i => b i k) L (𝓝 (a k))) :
    Tendsto (fun i => M2 S (b i)) L (𝓝 (M2 S a)) :=
  tendsto_finsetSum _ fun k _ => ((h k).norm).pow 2

lemma tendsto_M4 (S : Finset ℂ) (h : ∀ k, Tendsto (fun i => b i k) L (𝓝 (a k))) :
    Tendsto (fun i => M4 S (b i)) L (𝓝 (M4 S a)) := by
  refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun m _ =>
    tendsto_finsetSum _ fun n _ => ?_
  split_ifs
  · exact (((h k).mul (h l)).mul (h m)).mul (h n)
  · exact tendsto_const_nhds

/-- The inequality between stars passes to limits of the amplitudes. -/
lemma le4_limit [L.NeBot] (h : ∀ k, Tendsto (fun i => b i k) L (𝓝 (a k))) (hb : ∀ i k, ‖b i k‖ ≤ ‖a k‖)
    (hs : Summable fun u : StarI => M2 (starSet u) a) (T : Finset StarI) {m : ℝ}
    (hm : ∀ i, ∑ u ∈ T, (M4 (starSet u) (b i)).re + 17 / 20 *
      ((∑' u : StarI, M2 (starSet u) (b i)) ^ 2 - ∑' u : StarI, M2 (starSet u) (b i) ^ 2) ≤ m) :
    ∑ u ∈ T, (M4 (starSet u) a).re + 17 / 20 *
      ((∑' u : StarI, M2 (starSet u) a) ^ 2 - ∑' u : StarI, M2 (starSet u) a ^ 2) ≤ m := by
  have hle : ∀ i (u : StarI), M2 (starSet u) (b i) ≤ M2 (starSet u) a := fun i u =>
    Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hb i k) 2
  have t2 : Tendsto (fun i => ∑' u : StarI, M2 (starSet u) (b i)) L (𝓝 (∑' u : StarI, M2 (starSet u) a)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun u => tendsto_M2 _ h)
      (Eventually.of_forall fun i u => ?_)
    rw [Real.norm_of_nonneg (M2_nonneg _ _)]; exact hle i u
  have hs2 : Summable fun u : StarI => M2 (starSet u) a ^ 2 := by
    refine Summable.of_nonneg_of_le (fun u => by positivity) (fun u => ?_)
      (hs.mul_left (∑' u : StarI, M2 (starSet u) a))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hs.le_tsum u fun v _ => M2_nonneg _ _) (M2_nonneg _ _)
  have t22 : Tendsto (fun i => ∑' u : StarI, M2 (starSet u) (b i) ^ 2) L (𝓝 (∑' u : StarI, M2 (starSet u) a ^ 2)) := by
    refine tendsto_tsum_of_dominated_convergence hs2 (fun u => (tendsto_M2 _ h).pow 2)
      (Eventually.of_forall fun i u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (M2_nonneg _ _) (hle i u) 2
  have t4 : Tendsto (fun i => ∑ u ∈ T, (M4 (starSet u) (b i)).re) L (𝓝 (∑ u ∈ T, (M4 (starSet u) a).re)) :=
    tendsto_finsetSum _ fun u _ => (Complex.continuous_re.tendsto _).comp (tendsto_M4 _ h)
  exact le_of_tendsto (t4.add (((t2.pow 2).sub t22).const_mul (17/20))) (Eventually.of_forall hm)

end limits

/-- A Følner set for the pair `(S, n)`. -/
noncomputable def folner (p : Finset ℂ × ℕ) : Finset ℂ :=
  (exists_folner p.1 (Nat.one_div_pos_of_nat (α := ℝ) (n := p.2))).choose

lemma folner_nonempty (p : Finset ℂ × ℕ) : (folner p).Nonempty :=
  (exists_folner p.1 (Nat.one_div_pos_of_nat (α := ℝ) (n := p.2))).choose_spec.1

lemma folner_coef (p : Finset ℂ × ℕ) {k : ℂ} (hk : k ∈ p.1) : 1 - 1 / ((p.2 : ℝ) + 1) ≤ coef (folner p) k :=
  (exists_folner p.1 (Nat.one_div_pos_of_nat (α := ℝ) (n := p.2))).choose_spec.2 k hk

lemma tendsto_coef (k : ℂ) : Tendsto (fun p : Finset ℂ × ℕ => coef (folner p) k) atTop (𝓝 1) := by
  have h1 : Tendsto (fun p : Finset ℂ × ℕ => 1 - 1 / ((p.2 : ℝ) + 1)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h2
    have h3 : Tendsto (fun p : Finset ℂ × ℕ => p.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    exact h2.comp h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun p => coef_le _ _)
  filter_upwards [eventually_ge_atTop (({k}, 0) : Finset ℂ × ℕ)] with p hp
  exact folner_coef p (hp.1 (Finset.mem_singleton_self k))

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

namespace KField
variable [ErgodicVAdd ℂ Ω P] {f : Lp ℂ 4 P} {g : Bool → Lp ℂ 4 P} (h : KField P f g)
  {a : ℂ → ℂ} (ha : IsAmp f a)
include h ha

omit h in
lemma sum_M2_le (T : Finset StarI) : ∑ u ∈ T, M2 (starSet u) a ≤ ‖incl P f‖ ^ 2 := by
  classical
  have h1 := sum_atoms_le f (T.biUnion starSet)
  rw [sum_biUnion] at h1
  refine le_trans (le_of_eq ?_) h1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
  rw [ha.norm]

omit h in
lemma sum2 : Summable fun u : StarI => M2 (starSet u) a :=
  summable_of_sum_le (fun _ => M2_nonneg _ _) (sum_M2_le ha)

lemma quartic_fejer {F : Finset ℂ} (hF : F.Nonempty) (T : Finset StarI) :
    ∑ u ∈ T, (M4 (starSet u) fun k => coef F k * a k).re + 17 / 20 *
      ((∑' u : StarI, M2 (starSet u) fun k => coef F k * a k) ^ 2
        - ∑' u : StarI, (M2 (starSet u) fun k => coef F k * a k) ^ 2) ≤ ‖f‖ ^ 4 := by
  classical
  set S := (diffs F).filter (· ∈ Kset) with hS
  have e1 : fejer F f = ∑ k ∈ S, (coef F k : ℂ) • at4 k f := by
    rw [fejer, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · rw [h.at4_K hk, smul_zero]
  have hr := fejer_real hF h.real
  have h4 := fejer_norm_le hF f
  rw [e1] at hr h4
  have h5 := quartic_sum ha S (coef F) hr
  have hK : ∀ k ∈ S, k ∈ Kset := fun k hk => (Finset.mem_filter.1 hk).2
  have ht : IsTrig S fun k => coef F k * a k := by
    refine ⟨fun k hk => ?_, fun k => ?_⟩
    · rw [hS, Finset.mem_filter] at *
      exact ⟨neg_mem_diffs hk.1, neg_mem_K_iff.2 hk.2⟩
    · rw [coef_neg, ha.conj h.real, map_mul, conj_ofReal]
  have h0 : ∀ k, k ∉ S → (coef F k : ℂ) * a k = 0 := fun k hk => by
    by_cases h1 : k ∈ Kset
    · have : k ∉ diffs F := fun h2 => hk (Finset.mem_filter.2 ⟨h2, h1⟩)
      rw [coef_eq_zero this]; simp
    · rw [h.amp_K ha h1, mul_zero]
  refine ((trig_starBound hK ht h0).le4 T).trans ?_
  rw [← h5]
  exact pow_le_pow_left₀ (norm_nonneg _) h4 4

/-- **The star bounds for ergodic fields.** -/
theorem starBound : StarBound a (‖incl P f‖ ^ 2) (⟪incl P f, mul4 P f f⟫_ℂ).re (‖f‖ ^ 4) := by
  refine ⟨ha.conj h.real, sum2 ha, (sum2 ha).tsum_le_of_sum_le (sum_M2_le ha), ?_, fun T => ?_⟩
  · exact ((Complex.hasSum_iff _ _).1 (h.sum3 ha)).1
  · refine le4_limit (L := (atTop : Filter (Finset ℂ × ℕ))) (b := fun p k => coef (folner p) k * a k)
      (fun k => ?_) (fun p k => ?_) (sum2 ha) T fun p => h.quartic_fejer ha (folner_nonempty p) T
    · have := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_coef k)).mul_const (a k)
      simpa using this
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coef_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (coef_le _ _)

end KField
end Dodecagonal
