import Dodecagonal.ModEnergy

/-! # Completing the square on the part of the spectrum away from the circles -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Rep Set
open scoped SchwartzMap InnerProductSpace ENNReal

/-- the wave vectors at distance at least `2η₁` from both circles -/
noncomputable def QQ : Set ℂ := {k | 2 / 100 ≤ |‖k‖ - 1| ∧ 2 / 100 ≤ |‖k‖ - q|}
/-- its part in a large ball -/
noncomputable def SQ : Set ℂ := QQ ∩ Metric.closedBall 0 10
lemma QQ_meas : MeasurableSet QQ := by
  have h1 : Measurable fun k : ℂ => |‖k‖ - 1| := by fun_prop
  have h2 : Measurable fun k : ℂ => |‖k‖ - q| := by fun_prop
  exact (measurableSet_le measurable_const h1).inter (measurableSet_le measurable_const h2)
lemma SQ_meas : MeasurableSet SQ := QQ_meas.inter measurableSet_closedBall

/-- a lower bound for the weight away from the circles -/
noncomputable def k0 : ℝ := 1 / 10 ^ 7
lemma sq_far {k : ℂ} {c : ℝ} (hc : 1 ≤ c) (h : 2 / 100 ≤ |‖k‖ - c|) : 4 / 10 ^ 4 ≤ (c ^ 2 - ‖k‖ ^ 2) ^ 2 := by
  have h1 : (2 / 100 : ℝ) ^ 2 ≤ (‖k‖ - c) ^ 2 := by rw [← sq_abs (‖k‖ - c)]; exact pow_le_pow_left₀ (by norm_num) h 2
  have h2 : (1 : ℝ) ≤ (c + ‖k‖) ^ 2 := by nlinarith [norm_nonneg k]
  have h3 : (c ^ 2 - ‖k‖ ^ 2) ^ 2 = (‖k‖ - c) ^ 2 * (c + ‖k‖) ^ 2 := by ring
  rw [h3]; nlinarith [mul_le_mul h1 h2 zero_le_one (sq_nonneg _)]
lemma W_far {k : ℂ} (h : k ∈ QQ) : k0 ≤ Wsym k := by
  have h1 := sq_far le_rfl h.1
  have h2 := sq_far (by linarith [q_bds.1]) h.2
  rw [one_pow] at h1
  rw [Wsym, ← q_sq, k0]
  have := mul_le_mul h1 h2 (by norm_num) (by positivity)
  linarith
lemma Q_bds' : 3.7 < Q ∧ Q < 3.8 := by rw [← q_sq]; have := q_bds; constructor <;> nlinarith
lemma W_le {k : ℂ} (h : ‖k‖ ≤ 10) : Wsym k ≤ 10 ^ 8 := by
  have h0 := norm_nonneg k
  have h1 : ‖k‖ ^ 2 ≤ 100 := by nlinarith
  have h2 := sq_nonneg ‖k‖
  have h3 := Q_bds'
  have h4 : (1 - ‖k‖ ^ 2) ^ 2 ≤ 100 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h5 : (Q - ‖k‖ ^ 2) ^ 2 ≤ 100 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  rw [Wsym]
  calc _ ≤ (100 : ℝ) ^ 2 * 100 ^ 2 := mul_le_mul h4 h5 (sq_nonneg _) (by norm_num)
    _ = _ := by norm_num
lemma W_lip {k v : ℂ} (h : ‖k‖ ≤ 10) (h' : ‖v‖ ≤ 10) : |Wsym k - Wsym v| ≤ 10 ^ 7 * |‖k‖ ^ 2 - ‖v‖ ^ 2| := by
  have h0 := norm_nonneg k
  have h0' := norm_nonneg v
  set x := ‖k‖ ^ 2
  set y := ‖v‖ ^ 2
  have h1 : x ≤ 100 := by simp only [x]; nlinarith
  have h1' : y ≤ 100 := by simp only [y]; nlinarith
  have h2 : 0 ≤ x := sq_nonneg _
  have h2' : 0 ≤ y := sq_nonneg _
  have h3 := Q_bds'
  have e : Wsym k - Wsym v = ((1 - x) * (Q - x) + (1 - y) * (Q - y)) * (x + y - 1 - Q) * (x - y) := by simp only [Wsym, x, y]; ring
  have a1 : |x + y - 1 - Q| ≤ 200 := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : ∀ z : ℝ, 0 ≤ z → z ≤ 100 → |(1 - z) * (Q - z)| ≤ 100 * 100 := fun z hz hz' => by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
  have a3 := (abs_add_le ((1 - x) * (Q - x)) ((1 - y) * (Q - y))).trans (add_le_add (a2 x h2 h1) (a2 y h2' h1'))
  rw [e, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc _ ≤ ((100 : ℝ) * 100 + 100 * 100) * 200 := mul_le_mul a3 a1 (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

/-- the multiplier `(C W - 3/8)⁻¹` on `SQ` -/
noncomputable def iA (C : ℝ) : ℂ → ℝ := SQ.indicator fun k => (C * Wsym k - 3 / 8)⁻¹
lemma A_pos {C : ℝ} (hC : 10 ^ 7 ≤ C) {k : ℂ} (h : k ∈ QQ) : C * k0 / 2 ≤ C * Wsym k - 3 / 8 ∧ C * Wsym k / 2 ≤ C * Wsym k - 3 / 8 ∧ 0 < C * Wsym k - 3 / 8 := by
  have h1 := W_far h
  have h2 : C * k0 ≤ C * Wsym k := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : 1 ≤ C * k0 := by rw [k0]; linarith
  exact ⟨by linarith, by linarith, by linarith⟩
lemma iA_nonneg {C : ℝ} (hC : 10 ^ 7 ≤ C) (k : ℂ) : 0 ≤ iA C k := by
  by_cases h : k ∈ SQ
  · rw [iA, indicator_of_mem h]; exact (inv_pos.2 (A_pos hC h.1).2.2).le
  · rw [iA, indicator_of_notMem h]
lemma iA_le {C : ℝ} (hC : 10 ^ 7 ≤ C) (k : ℂ) : iA C k ≤ 2 := by
  by_cases h : k ∈ SQ
  · rw [iA, indicator_of_mem h]
    have h1 := (A_pos hC h.1).1
    have h3 : 1 ≤ C * k0 := by rw [k0]; linarith
    calc _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 2 := by norm_num
  · rw [iA, indicator_of_notMem h]; norm_num
lemma iA_meas (C : ℝ) : Measurable (iA C) := ((Wsym_continuous.measurable.const_mul C).sub_const _).inv.indicator SQ_meas

section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}

lemma rs_sum {ι : Type*} (T : Finset ι) (g : ι → X) {b : ℂ → ℝ} (hb : Bmr b) : R.rs (∑ s ∈ T, g s) b = ∑ s ∈ T, R.rs (g s) b := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have := R.rs_vsmul hb 0 (0 : X)
    rwa [zero_smul, zero_smul] at this
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, R.rs_vadd hb, ih]
lemma orth_mult {f g : X} {s t : Set ℂ} (hs : MeasurableSet s) (hd : Disjoint s t) (h : R.Con f s) (h' : R.Con g t) {b : ℂ → ℝ} (hb : Bmr b) :
    ⟪R.rs f b, R.rs g b⟫_ℂ = 0 := by
  obtain ⟨hm, B, hB⟩ := hb
  have hb' : Bmr fun k => s.indicator (fun _ => (1 : ℝ)) k * (b k * b k) := ⟨(measurable_const.indicator hs).mul (hm.mul hm), B * B, fun k => by
    have h1 := abs_nonneg (b k)
    have h2 := mul_le_mul (hB k) (hB k) h1 (h1.trans (hB k))
    by_cases hk : k ∈ s
    · simp only [indicator_of_mem hk, one_mul, abs_mul]; exact h2
    · simp only [indicator_of_notMem hk, zero_mul, abs_zero]; exact (mul_nonneg h1 h1).trans h2⟩
  have hbb : Bmr fun k => b k * b k := ⟨hm.mul hm, B * B, fun k => by
    have h1 := abs_nonneg (b k)
    rw [abs_mul]; exact mul_le_mul (hB k) (hB k) h1 (h1.trans (hB k))⟩
  rw [R.rs_inner ⟨hm, B, hB⟩ ⟨hm, B, hB⟩]
  conv_lhs => rw [← h.ind hs]
  rw [R.rs_inner (ind_bmr hs) hbb, h'.rs_congr (hb'.bmu.memLp _) (b := fun _ => 0) fun k hk => by
    have hk' : k ∉ s := fun h2 => Set.disjoint_left.1 hd h2 hk
    simp [hk']]
  have : R.rs g (fun _ => 0) = 0 := by
    have := R.sp_smul (f := g) (m := fun _ => 1) (memLp_const 1) 0
    rw [zero_smul] at this
    simpa [rs] using this
  rw [this, inner_zero_right]

theorem square {ι : Type*} (T : Finset ι) (g : ι → X) (B : ι → Set ℂ) (hB : ∀ s ∈ T, MeasurableSet (B s)) (hb : ∀ s ∈ T, B s ⊆ Metric.closedBall 0 10)
    (hd : ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → Disjoint (B s) (B s')) (hg : ∀ s ∈ T, R.Con (g s) (B s)) {H : X} (hH : R.Con H QQ) (hW : Integrable Wsym (R.spec H))
    {C : ℝ} (hC : 10 ^ 7 ≤ C) : -(1 / 4 * ∑ s ∈ T, ∫ k, iA C k ∂(R.spec (g s))) ≤ (∫ k, (C * Wsym k - 3 / 8) ∂(R.spec H)) + (⟪∑ s ∈ T, g s, H⟫_ℂ).re := by
  classical
  set a : ℂ → ℝ := SQ.indicator fun k => √(C * Wsym k - 3 / 8) with ha
  set b : ℂ → ℝ := fun k => √(iA C k) with hbd
  have ham : Bmr a := by
    refine ⟨((Wsym_continuous.measurable.const_mul C).sub_const _).sqrt.indicator SQ_meas, √(C * 10 ^ 8), fun k => ?_⟩
    by_cases hk : k ∈ SQ
    · rw [ha, indicator_of_mem hk, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have := mul_le_mul_of_nonneg_left (W_le (by simpa using hk.2)) (by linarith : 0 ≤ C)
      linarith
    · rw [ha, indicator_of_notMem hk, abs_zero]; exact Real.sqrt_nonneg _
  have hbm : Bmr b := ⟨(iA_meas C).sqrt, √2, fun k => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (iA_le hC k)⟩
  have hab : ∀ k, b k * a k = SQ.indicator (fun _ => 1) k := fun k => by
    by_cases hk : k ∈ SQ
    · simp only [hbd, ha, iA, indicator_of_mem hk]
      rw [← Real.sqrt_mul (inv_pos.2 (A_pos hC hk.1).2.2).le, inv_mul_cancel₀ (A_pos hC hk.1).2.2.ne', Real.sqrt_one]
    · simp only [ha, indicator_of_notMem hk, mul_zero]
  set G := ∑ s ∈ T, g s with hGd
  have hGc : R.Con G (Metric.closedBall 0 10) := by
    rw [hGd]
    refine Finset.sum_induction g (fun f => R.Con f (Metric.closedBall 0 10)) (fun f f' h h' => h.add measurableSet_closedBall h') ?_ fun s hs => (hg s hs).mono (hb s hs)
    have := (hH.mono (t := Set.univ) (subset_univ _))
    have h0 : R.Con ((0 : ℂ) • H) (Metric.closedBall 0 10) := by
      rw [con_iff measurableSet_closedBall, R.rs_vsmul (ind_bmr measurableSet_closedBall.compl), zero_smul]
    rwa [zero_smul] at h0
  have e1 : ⟪R.rs G b, R.rs H a⟫_ℂ = ⟪G, H⟫_ℂ := by
    rw [R.rs_inner hbm ham]
    conv_rhs => rw [← hGc.ind measurableSet_closedBall, ← hH.ind QQ_meas, R.rs_inner (ind_bmr measurableSet_closedBall) (ind_bmr QQ_meas)]
    congr 2; funext k; rw [hab]
    by_cases h1 : k ∈ QQ <;> by_cases h2 : k ∈ Metric.closedBall (0 : ℂ) 10
    · rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem (show k ∈ SQ from ⟨h1, h2⟩), one_mul]
    · rw [indicator_of_notMem h2, zero_mul, indicator_of_notMem (show k ∉ SQ from fun h => h2 h.2)]
    · rw [indicator_of_notMem h1, mul_zero, indicator_of_notMem (show k ∉ SQ from fun h => h1 h.1)]
    · rw [indicator_of_notMem h1, mul_zero, indicator_of_notMem (show k ∉ SQ from fun h => h1 h.1)]
  have ns : ∀ {f : X} {c : ℂ → ℝ}, Bmr c → ‖R.rs f c‖ ^ 2 = ∫ k, c k ^ 2 ∂(R.spec f) := fun {f c} hc => by
    rw [rs, R.norm_sp_sq (hc.bmu.memLp _)]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [norm_real, Real.norm_eq_abs, sq_abs]
  have e2 : ‖R.rs G b‖ ^ 2 = ∑ s ∈ T, ∫ k, iA C k ∂(R.spec (g s)) := by
    have h1 : ∀ s ∈ T, ⟪R.rs (g s) b, ∑ s' ∈ T, R.rs (g s') b⟫_ℂ = ((∫ k, iA C k ∂(R.spec (g s)) : ℝ) : ℂ) := fun s hs => by
      rw [inner_sum, Finset.sum_eq_single_of_mem s hs fun s' hs' hne => orth_mult (hB s hs) (hd s hs s' hs' hne.symm) (hg s hs) (hg s' hs') hbm,
        inner_self_eq_norm_sq_to_K]
      have := ns (f := g s) hbm
      simp only [hbd, Real.sq_sqrt (iA_nonneg hC _)] at this
      rw [← this]; norm_cast
    have h2 : ((‖R.rs G b‖ ^ 2 : ℝ) : ℂ) = ((∑ s ∈ T, ∫ k, iA C k ∂(R.spec (g s)) : ℝ) : ℂ) := by
      have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (R.rs G b)
      rw [ofReal_pow]
      refine h3.symm.trans ?_
      rw [hGd, rs_sum T g hbm, sum_inner, ofReal_sum]
      exact Finset.sum_congr rfl h1
    exact_mod_cast h2
  have e3 : ‖R.rs H a‖ ^ 2 ≤ ∫ k, (C * Wsym k - 3 / 8) ∂(R.spec H) := by
    rw [ns ham]
    refine integral_mono_ae ?_ ((hW.const_mul C).sub (integrable_const _)) (Filter.Eventually.mono hH fun k hk => ?_)
    · have h1 := (ham.bmu.memLp (R.spec H)).integrable_norm_pow two_ne_zero
      refine h1.congr (Eventually.of_forall fun k => ?_)
      simp only [norm_real, Real.norm_eq_abs, sq_abs]
    · by_cases hk' : k ∈ SQ
      · simp only [ha, indicator_of_mem hk', Real.sq_sqrt (A_pos hC hk).2.2.le, le_refl]
      · simp only [ha, indicator_of_notMem hk']; have := (A_pos hC hk).2.2; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact this.le
  have e4 : 0 ≤ ‖((1 / 2 : ℝ) : ℂ) • R.rs G b + R.rs H a‖ ^ 2 := sq_nonneg _
  have e5 := norm_add_sq (𝕜 := ℂ) (((1 / 2 : ℝ) : ℂ) • R.rs G b) (R.rs H a)
  rw [inner_smul_left, conj_ofReal, e1, norm_smul, mul_pow, e2, norm_real, Real.norm_eq_abs, sq_abs] at e5
  have e6 : RCLike.re (((1 / 2 : ℝ) : ℂ) * ⟪G, H⟫_ℂ) = 1 / 2 * (⟪G, H⟫_ℂ).re := re_ofReal_mul _ _
  rw [e6] at e5
  linarith
end

/-! ### Integrals of the multiplier against the measure of one term -/

section
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {C N : ℝ} {v : ℂ}

lemma iA_int (hC : 10 ^ 7 ≤ C) : Integrable (iA C) μ := Integrable.of_bound (iA_meas C).aestronglyMeasurable 2 (Eventually.of_forall fun k => by
  rw [Real.norm_eq_abs, abs_of_nonneg (iA_nonneg hC k)]; exact iA_le hC k)

/-- terms whose frequency is not on the circles -/
lemma iA_off (hC : 10 ^ 7 ≤ C) (hv : ‖v‖ ≤ 10) (hW : 0 < Wsym v) (hi : Integrable (fun k => (‖k‖ ^ 2 - ‖v‖ ^ 2) ^ 2) μ) :
    ∫ k, iA C k ∂μ ≤ μ.real univ / (C * Wsym v) + 10 ^ 14 / (C * Wsym v) * (√(μ.real univ) * √(∫ k, (‖k‖ ^ 2 - ‖v‖ ^ 2) ^ 2 ∂μ)) + 10 ^ 14 / C ^ 2 * μ.real univ := by
  have hC0 : 0 < C := by linarith
  have h1 : ∀ k, iA C k ≤ 1 / (C * Wsym v) + 10 ^ 14 / (C * Wsym v) * |‖k‖ ^ 2 - ‖v‖ ^ 2| + 10 ^ 14 / C ^ 2 := by
    intro k
    by_cases hk : k ∈ SQ
    · rw [iA, indicator_of_mem hk]
      obtain ⟨p1, p2, p3⟩ := A_pos hC hk.1
      have w1 := W_far hk.1
      have w0 : 0 < Wsym k := lt_of_lt_of_le (by rw [k0]; norm_num) w1
      have w2 := W_lip (by simpa using hk.2) hv
      have s1 : (C * Wsym k - 3 / 8)⁻¹ ≤ 1 / (C * Wsym k) + 10 ^ 14 / C ^ 2 := by
        have e : (C * Wsym k - 3 / 8)⁻¹ = 1 / (C * Wsym k) + 3 / 8 / (C * Wsym k * (C * Wsym k - 3 / 8)) := by
          have n1 : C * Wsym k ≠ 0 := (mul_pos hC0 w0).ne'
          rw [inv_eq_one_div, div_add_div _ _ n1 (mul_pos (mul_pos hC0 w0) p3).ne', div_eq_div_iff p3.ne' (mul_ne_zero n1 (mul_pos (mul_pos hC0 w0) p3).ne')]; ring
        rw [e]
        refine add_le_add_right ?_ _
        have h2 : C * k0 * (C * k0 / 2) ≤ C * Wsym k * (C * Wsym k - 3 / 8) :=
          mul_le_mul (mul_le_mul_of_nonneg_left w1 hC0.le) p1 (by rw [k0]; positivity) (by positivity)
        refine (div_le_div_of_nonneg_left (by norm_num) (by rw [k0]; positivity) h2).trans ?_
        rw [k0, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < C ^ 2 := by positivity
        nlinarith
      have s2 : 1 / (C * Wsym k) ≤ 1 / (C * Wsym v) + 10 ^ 14 / (C * Wsym v) * |‖k‖ ^ 2 - ‖v‖ ^ 2| := by
        have e : 1 / (C * Wsym k) = 1 / (C * Wsym v) + (Wsym v - Wsym k) / Wsym k / (C * Wsym v) := by field_simp; ring
        rw [e]
        refine add_le_add_right ?_ _
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ w0]
        have h3 : Wsym v - Wsym k ≤ 10 ^ 7 * |‖k‖ ^ 2 - ‖v‖ ^ 2| := by
          refine le_trans ?_ w2; rw [abs_sub_comm]; exact le_abs_self _
        have h4 := mul_le_mul_of_nonneg_left w1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 14) (abs_nonneg (‖k‖ ^ 2 - ‖v‖ ^ 2)))
        rw [k0] at h4
        linarith
      linarith
    · rw [iA, indicator_of_notMem hk]
      have := abs_nonneg (‖k‖ ^ 2 - ‖v‖ ^ 2)
      positivity
  have hm : Integrable (fun k : ℂ => |‖k‖ ^ 2 - ‖v‖ ^ 2|) μ := by
    have hmem : MemLp (fun k : ℂ => ‖k‖ ^ 2 - ‖v‖ ^ 2) 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).2 hi
    exact (hmem.integrable one_le_two).abs
  have cs : ∫ k, |‖k‖ ^ 2 - ‖v‖ ^ 2| ∂μ ≤ √(μ.real univ) * √(∫ k, (‖k‖ ^ 2 - ‖v‖ ^ 2) ^ 2 ∂μ) := by
    rw [← Real.sqrt_mul measureReal_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    set J := ∫ k, |‖k‖ ^ 2 - ‖v‖ ^ 2| ∂μ
    set m := μ.real univ
    have h2 : 0 ≤ ∫ k, (m * |‖k‖ ^ 2 - ‖v‖ ^ 2| - J) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have h3 : ∫ k, (m * |‖k‖ ^ 2 - ‖v‖ ^ 2| - J) ^ 2 ∂μ = m ^ 2 * ∫ k, (‖k‖ ^ 2 - ‖v‖ ^ 2) ^ 2 ∂μ - 2 * m * J * J + J ^ 2 * m := by
      have e : ∀ k : ℂ, (m * |‖k‖ ^ 2 - ‖v‖ ^ 2| - J) ^ 2 = m ^ 2 * (‖k‖ ^ 2 - ‖v‖ ^ 2) ^ 2 - 2 * m * J * |‖k‖ ^ 2 - ‖v‖ ^ 2| + J ^ 2 := fun k => by
        rw [← sq_abs (‖k‖ ^ 2 - ‖v‖ ^ 2)]; ring
      simp only [e]
      have k1 : Integrable (fun k : ℂ => m ^ 2 * (‖k‖ ^ 2 - ‖v‖ ^ 2) ^ 2) μ := hi.const_mul _
      have k2 : Integrable (fun k : ℂ => 2 * m * J * |‖k‖ ^ 2 - ‖v‖ ^ 2|) μ := hm.const_mul _
      have k3 : Integrable (fun k : ℂ => m ^ 2 * (‖k‖ ^ 2 - ‖v‖ ^ 2) ^ 2 - 2 * m * J * |‖k‖ ^ 2 - ‖v‖ ^ 2|) μ := k1.sub k2
      rw [integral_add k3 (integrable_const _), integral_sub k1 k2, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
      ring
    rw [h3] at h2
    rcases (measureReal_nonneg : 0 ≤ μ.real univ).eq_or_lt with h4 | h4
    · have h5 : J = 0 := by
        have : μ univ = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h4.symm
        simp only [J, Measure.measure_univ_eq_zero.1 this, integral_zero_measure]
      rw [h5, show m = 0 from h4.symm]; simp
    · have h5 : 0 ≤ m * (m * ∫ k, (‖k‖ ^ 2 - ‖v‖ ^ 2) ^ 2 ∂μ - J ^ 2) := by nlinarith
      have := nonneg_of_mul_nonneg_right h5 h4
      linarith
  have h5 : Integrable (fun k : ℂ => 1 / (C * Wsym v) + 10 ^ 14 / (C * Wsym v) * |‖k‖ ^ 2 - ‖v‖ ^ 2|) μ := (integrable_const _).add (hm.const_mul _)
  have h6 : Integrable (fun k : ℂ => 1 / (C * Wsym v) + 10 ^ 14 / (C * Wsym v) * |‖k‖ ^ 2 - ‖v‖ ^ 2| + 10 ^ 14 / C ^ 2) μ := h5.add (integrable_const _)
  refine (integral_mono (iA_int hC) h6 h1).trans ?_
  rw [integral_add h5 (integrable_const _), integral_add (integrable_const _) (hm.const_mul _), integral_const, integral_const, integral_const_mul, smul_eq_mul, smul_eq_mul]
  have := mul_le_mul_of_nonneg_left cs (show 0 ≤ 10 ^ 14 / (C * Wsym v) by positivity)
  rw [mul_one_div, mul_comm (μ.real univ) (10 ^ 14 / C ^ 2)]
  linarith

/-- terms whose frequency is on one of the circles -/
lemma iA_on (hC : 10 ^ 7 ≤ C) (hv : ‖v‖ = 1 ∨ ‖v‖ = q) (hi : Integrable (fun k => (‖k‖ ^ 2 - ‖v‖ ^ 2) ^ 2) μ) :
    ∫ k, iA C k ∂μ ≤ 10 ^ 11 / C * ∫ k, (‖k‖ ^ 2 - ‖v‖ ^ 2) ^ 2 ∂μ := by
  have hC0 : 0 < C := by linarith
  rw [← integral_const_mul]
  refine integral_mono (iA_int hC) (hi.const_mul _) fun k => ?_
  by_cases hk : k ∈ SQ
  · have h1 : 4 / 10 ^ 4 ≤ (‖k‖ ^ 2 - ‖v‖ ^ 2) ^ 2 := by
      rw [show (‖k‖ ^ 2 - ‖v‖ ^ 2) ^ 2 = (‖v‖ ^ 2 - ‖k‖ ^ 2) ^ 2 by ring]
      rcases hv with h | h <;> rw [h]
      · exact sq_far le_rfl hk.1.1
      · exact sq_far (by linarith [q_bds.1]) hk.1.2
    simp only [iA, indicator_of_mem hk]
    have h2 := (A_pos hC hk.1).1
    have h3 : (C * Wsym k - 3 / 8)⁻¹ ≤ (C * k0 / 2)⁻¹ := inv_anti₀ (by rw [k0]; positivity) h2
    have h4 : (C * k0 / 2)⁻¹ ≤ 10 ^ 11 / C * (4 / 10 ^ 4) := by
      rw [k0, inv_eq_one_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact h3.trans (h4.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
  · simp only [iA, indicator_of_notMem hk]; positivity
end
end Dodecagonal
