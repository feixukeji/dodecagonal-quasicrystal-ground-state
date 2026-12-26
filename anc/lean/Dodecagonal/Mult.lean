import Dodecagonal.Calculus

/-! # Multipliers as operators: linearity in the vector, adjoints, matrix positivity -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex
open scoped InnerProductSpace ENNReal

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)

/-- trigonometric sums as functions -/
noncomputable def trg (c : ℂ →₀ ℂ) (k : ℂ) : ℂ := c.sum fun x a => a * ex x k

lemma trg_continuous (c : ℂ →₀ ℂ) : Continuous (trg c) := by
  unfold trg Finsupp.sum
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (ex_continuous x)
lemma trg_memLp (c : ℂ →₀ ℂ) (μ : Measure ℂ) [IsFiniteMeasure μ] : MemLp (trg c) 2 μ := by
  have : trg c = fun k => ∑ x ∈ c.support, c x * ex x k := rfl
  rw [this]
  exact memLp_finsetSum _ fun x _ => (ex_memLp x).const_mul _

lemma expo_coe (c : ℂ →₀ ℂ) (μ : Measure ℂ) [IsFiniteMeasure μ] : expo μ c = (trg_memLp c μ).toLp (trg c) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, ← MemLp.toLp_zero (MemLp.zero (μ := μ) (p := 2) (ε := ℂ))]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall fun k => by simp [trg])
  | add c d hc hd =>
    rw [map_add, hc, hd, ← MemLp.toLp_add]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall fun k => by
      simp only [trg, Pi.add_apply]; rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)])
  | single x a =>
    rw [expo, Finsupp.linearCombination_single, ← MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall fun k => by simp [trg])

lemma orb_sp (f : X) (c : ℂ →₀ ℂ) : R.orb f c = R.sp f (trg c) := by
  rw [R.sp_def (trg_memLp c _), ← expo_coe]
  exact ((R.orb f).extendOfIsometry_eq expo_dense (R.orb_norm f) c).symm

lemma lint2 {μ : Measure ℂ} {u : ℂ → ℂ} (h : AEStronglyMeasurable u μ) : eLpNorm u 2 μ ^ 2 = ∫⁻ k, ‖u k‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

lemma enorm_sp {f : X} {u : ℂ → ℂ} (h : MemLp u 2 (R.spec f)) : ‖R.sp f u‖ₑ ^ 2 = ∫⁻ k, ‖u k‖ₑ ^ 2 ∂(R.spec f) := by
  rw [R.sp_def h, LinearIsometry.enorm_map, Lp.enorm_toLp, lint2 h.aestronglyMeasurable]

lemma tendsto_sq {u : ℕ → X} (h : Tendsto (fun n => ‖u n‖ₑ ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  have h5 := h.ennrpow_const (1 / 2)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h5
  refine h5.congr fun n => ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp

/-- approximation of a multiplier by trigonometric sums -/
lemma exists_approx (μ : Measure ℂ) [IsFiniteMeasure μ] {m : ℂ → ℂ} (h : MemLp m 2 μ) :
    ∃ c : ℕ → ℂ →₀ ℂ, Tendsto (fun n => ∫⁻ k, ‖trg (c n) k - m k‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h1 := expo_dense (μ := μ) (h.toLp m)
  rw [mem_closure_iff_seq_limit] at h1
  obtain ⟨u, hu, hl⟩ := h1
  choose c hc using hu
  refine ⟨c, ?_⟩
  have h2 : ∀ n, ∫⁻ k, ‖trg (c n) k - m k‖ₑ ^ 2 ∂μ = ‖u n - h.toLp m‖ₑ ^ 2 := by
    intro n
    rw [← hc, expo_coe, ← MemLp.toLp_sub, Lp.enorm_toLp, lint2 ((trg_memLp _ _).sub h).aestronglyMeasurable]; rfl
  simp only [h2]
  have h3 : Tendsto (fun n => ‖u n - h.toLp m‖ₑ) atTop (𝓝 0) := by
    have := (tendsto_sub_nhds_zero_iff.2 hl).enorm
    rwa [enorm_zero] at this
  simpa using h3.ennrpow_const 2

lemma sp_tendsto {μ : Measure ℂ} [IsFiniteMeasure μ] {m : ℂ → ℂ} (hm : MemLp m 2 μ) {c : ℕ → ℂ →₀ ℂ} (hc : Tendsto (fun n => ∫⁻ k, ‖trg (c n) k - m k‖ₑ ^ 2 ∂μ) atTop (𝓝 0))
    {f : X} (hf : R.spec f ≤ μ) : Tendsto (fun n => R.orb f (c n)) atTop (𝓝 (R.sp f m)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hm' := hm.mono_measure hf
  refine tendsto_sq (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun n => zero_le) fun n => ?_)
  simp only
  rw [orb_sp, ← R.sp_sub (trg_memLp _ _) hm', R.enorm_sp (u := fun k => trg (c n) k - m k) ((trg_memLp (c n) (R.spec f)).sub hm')]
  exact lintegral_mono' hf le_rfl

/-- bounded measurable multipliers -/
def Bmu (m : ℂ → ℂ) : Prop := Measurable m ∧ ∃ B : ℝ, ∀ k, ‖m k‖ ≤ B
variable {m n : ℂ → ℂ}
lemma Bmu.memLp (h : Bmu m) (μ : Measure ℂ) [IsFiniteMeasure μ] : MemLp m 2 μ := by
  obtain ⟨h1, B, hB⟩ := h
  exact MemLp.of_bound h1.aestronglyMeasurable B (Eventually.of_forall hB)
lemma Bmu.mul (h : Bmu m) (h' : Bmu n) : Bmu fun k => m k * n k := by
  obtain ⟨h1, B, hB⟩ := h
  obtain ⟨h1', B', hB'⟩ := h'
  exact ⟨h1.mul h1', B * B', fun k => by rw [norm_mul]; exact mul_le_mul (hB k) (hB' k) (norm_nonneg _) ((norm_nonneg _).trans (hB k))⟩
lemma Bmu.conj (h : Bmu m) : Bmu fun k => (starRingEnd ℂ) (m k) := by
  obtain ⟨h1, B, hB⟩ := h
  exact ⟨Complex.continuous_conj.measurable.comp h1, B, fun k => by rw [RCLike.norm_conj]; exact hB k⟩

theorem sp_vadd (h : Bmu m) (f g : X) : R.sp (f + g) m = R.sp f m + R.sp g m := by
  set μ := R.spec f + R.spec g + R.spec (f + g)
  obtain ⟨c, hc⟩ := exists_approx μ (h.memLp μ)
  have h1 := R.sp_tendsto (h.memLp μ) hc (f := f) (Measure.le_add_right (Measure.le_add_right le_rfl))
  have h2 := R.sp_tendsto (h.memLp μ) hc (f := g) (Measure.le_add_right (Measure.le_add_left le_rfl))
  have h3 := R.sp_tendsto (h.memLp μ) hc (f := f + g) (Measure.le_add_left le_rfl)
  refine tendsto_nhds_unique h3 ((h1.add h2).congr fun n => ?_)
  simp only [orb, Finsupp.linearCombination_apply, map_add, smul_add, Finsupp.sum, Finset.sum_add_distrib]
theorem sp_vsmul (h : Bmu m) (a : ℂ) (f : X) : R.sp (a • f) m = a • R.sp f m := by
  set μ := R.spec f + R.spec (a • f)
  obtain ⟨c, hc⟩ := exists_approx μ (h.memLp μ)
  have h1 := R.sp_tendsto (h.memLp μ) hc (f := f) (Measure.le_add_right le_rfl)
  have h3 := R.sp_tendsto (h.memLp μ) hc (f := a • f) (Measure.le_add_left le_rfl)
  refine tendsto_nhds_unique h3 ((h1.const_smul a).congr fun n => ?_)
  simp only [orb, Finsupp.linearCombination_apply, map_smul, Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _

theorem sp_sp {f : X} (h : MemLp m 2 (R.spec f)) (h' : Bmu n) : R.sp (R.sp f m) n = R.sp f fun k => n k * m k := by
  obtain ⟨c, hc⟩ := exists_approx (R.spec (R.sp f m)) (h'.memLp _)
  have h1 := R.sp_tendsto (h'.memLp _) hc (f := R.sp f m) le_rfl
  have hnm : MemLp (fun k => n k * m k) 2 (R.spec f) := by
    obtain ⟨h1, B, hB⟩ := h'
    exact R.bdd_memLp h1.aestronglyMeasurable hB h
  have ht : ∀ c : ℂ →₀ ℂ, MemLp (fun k => trg c k * m k) 2 (R.spec f) ∧ R.orb (R.sp f m) c = R.sp f fun k => trg c k * m k := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero =>
      have e : (fun k => trg 0 k * m k) = fun k => 0 * m k := by funext k; simp [trg]
      rw [e, R.sp_smul h, zero_smul, map_zero]; exact ⟨h.const_mul 0, rfl⟩
    | add c d hc hd =>
      have e : (fun k => trg (c + d) k * m k) = fun k => trg c k * m k + trg d k * m k := by
        funext k; simp only [trg]; rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring), add_mul]
      rw [e, R.sp_add hc.1 hd.1, map_add, hc.2, hd.2]; exact ⟨hc.1.add hd.1, rfl⟩
    | single x a =>
      have e : (fun k => trg (Finsupp.single x a) k * m k) = fun k => a * (ex x k * m k) := by funext k; simp [trg]; ring
      rw [e, R.sp_smul (R.ex_mul_memLp x h), ← R.U_sp h, orb, Finsupp.linearCombination_single]
      exact ⟨(R.ex_mul_memLp x h).const_mul a, rfl⟩
  refine tendsto_nhds_unique h1 ?_
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_sq (hc.congr fun j => ?_)
  rw [(ht (c j)).2, ← R.sp_sub (ht (c j)).1 hnm, R.enorm_sp (u := fun k => trg (c j) k * m k - n k * m k) ((ht (c j)).1.sub hnm), R.spec_sp h, lintegral_withDensity_eq_lintegral_mul₀]
  · refine lintegral_congr fun k => ?_
    simp only [Pi.mul_apply]
    rw [← sub_mul, enorm_mul, mul_pow, mul_comm]
    congr 1
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · exact (h.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  · exact ((trg_continuous _).aestronglyMeasurable.aemeasurable.sub h'.1.aemeasurable).enorm.pow_const 2

theorem inner_sp_sp (h : Bmu m) (h' : Bmu n) (f g : X) : ⟪R.sp f m, R.sp g n⟫_ℂ = ⟪f, R.sp g fun k => (starRingEnd ℂ) (m k) * n k⟫_ℂ := by
  have hc : Bmu fun k => (starRingEnd ℂ) (m k) * n k := h.conj.mul h'
  have hd : ∀ f, ⟪R.sp f m, R.sp f n⟫_ℂ = ⟪f, R.sp f fun k => (starRingEnd ℂ) (m k) * n k⟫_ℂ := by
    intro f
    rw [R.inner_sp (h.memLp _) (h'.memLp _)]
    conv_rhs => rw [← R.sp_one (f := f)]
    rw [R.sp_one]
    have h1 := R.inner_sp (f := f) (m := fun _ => 1) (memLp_const 1) (hc.memLp _)
    rw [R.sp_one] at h1
    rw [h1]; simp
  have e1 := hd (f + g)
  have e2 := hd (f + I • g)
  have e3 := hd f
  have e4 := hd g
  simp only [R.sp_vadd h, R.sp_vadd h', R.sp_vadd hc, R.sp_vsmul h, R.sp_vsmul h', R.sp_vsmul hc, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I] at e1 e2
  have e5 : I * (⟪R.sp f m, R.sp g n⟫_ℂ - ⟪R.sp g m, R.sp f n⟫_ℂ) = I * (⟪f, R.sp g fun k => (starRingEnd ℂ) (m k) * n k⟫_ℂ - ⟪g, R.sp f fun k => (starRingEnd ℂ) (m k) * n k⟫_ℂ) := by
    linear_combination e2 - e3 + I * I * e4
  have e6 := mul_left_cancel₀ I_ne_zero e5
  linear_combination (1 / 2) * e1 + (1 / 2) * e6 - (1 / 2) * e3 - (1 / 2) * e4

end Rep
end Dodecagonal
