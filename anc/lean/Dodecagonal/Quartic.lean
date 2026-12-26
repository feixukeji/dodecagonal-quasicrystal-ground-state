import Dodecagonal.Folner

/-! # Fejér means of a field and the quartic moment -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-! ### Norms as integrals -/

lemma norm4_pow (f : Lp ℂ 4 P) : ‖f‖ ^ 4 = ∫ ω, ‖f ω‖ ^ 4 ∂P := by
  have h := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by simp
  have h0 : 0 ≤ ∫ ω, ‖f ω‖ ^ (4:ℝ) ∂P := integral_nonneg fun ω => by positivity
  rw [h4] at h
  rw [Lp.norm_def, h, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

lemma norm2_sq (f : Lp ℂ 4 P) : ‖incl P f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  have h1 : ((‖incl P f‖ ^ 2 : ℝ) : ℂ) = ((∫ ω, ‖f ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
    have : ⟪incl P f, incl P f⟫_ℂ = ((‖incl P f‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← this, inner2, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [incl_coe f] with ω h
    rw [h, Complex.conj_mul']; push_cast; rfl
  exact_mod_cast h1

lemma incl_norm_le (f : Lp ℂ 4 P) : ‖incl P f‖ ≤ ‖f‖ := by
  have h1 : ‖one4 P‖ ≤ 1 := by
    have := Lp.norm_const_le (p := 4) (μ := P) (c := (1:ℂ))
    simpa [one4] using this
  have h2 : ‖incl P f‖ ≤ ‖f‖ * ‖one4 P‖ := mul4_norm_le f (one4 P)
  nlinarith [norm_nonneg f]

/-- Lower semicontinuity of the `L⁴` norm under `L²` convergence. -/
lemma norm4_le_of_tendsto {u : ℝ → Lp ℂ 4 P} {g : Lp ℂ 4 P}
    (h : Tendsto (fun r => incl P (u r)) atTop (𝓝 (incl P g))) {c : ℝ → ℝ} {C : ℝ}
    (hc : Tendsto c atTop (𝓝 C)) (hu : ∀ r, ‖u r‖ ≤ c r) : ‖g‖ ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : TendstoInMeasure P (fun r => (incl P (u r) : Ω → ℂ)) atTop (incl P g) :=
    tendstoInMeasure_of_tendsto_Lp h
  have h2 : ∀ᶠ r in atTop, eLpNorm (incl P (u r)) 4 P ≤ ENNReal.ofReal (C + ε) := by
    filter_upwards [hc.eventually (ge_mem_nhds (show C < C + ε by linarith))] with r hr
    rw [eLpNorm_congr_ae (incl_coe (u r))]
    have h3 : eLpNorm (u r) 4 P = ENNReal.ofReal ‖u r‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [h3]
    exact ENNReal.ofReal_le_ofReal ((hu r).trans hr)
  obtain ⟨l, hl, hl2⟩ := h1.exists_seq_tendsto_ae'
  have h4 : eLpNorm (incl P g) 4 P ≤ ENNReal.ofReal (C + ε) :=
    Lp.eLpNorm_le_of_ae_tendsto (hl.eventually h2) (fun n => Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _) hl2
  rw [eLpNorm_congr_ae (incl_coe g)] at h4
  have hC : 0 ≤ C := ge_of_tendsto hc (Eventually.of_forall fun r => (norm_nonneg _).trans (hu r))
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) h4

/-! ### Complex conjugation and sums -/

lemma star4_add (f g : Lp ℂ 4 P) : (star (f + g) : Lp ℂ 4 P) = star f + star g := by
  apply Lp.ext
  filter_upwards [star_coe (f + g), Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g), star_coe f,
    star_coe g] with ω h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, map_add]

lemma star4_zero : (star (0 : Lp ℂ 4 P) : Lp ℂ 4 P) = 0 := by
  rw [← norm_eq_zero, norm_star4, norm_zero]

lemma star4_sum {ι : Type*} (S : Finset ι) (f : ι → Lp ℂ 4 P) :
    (star (∑ i ∈ S, f i) : Lp ℂ 4 P) = ∑ i ∈ S, star (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [star4_zero]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, star4_add, ih]

lemma star4_smul (c : ℂ) (f : Lp ℂ 4 P) : (star (c • f) : Lp ℂ 4 P) = (starRingEnd ℂ) c • star f := by
  apply Lp.ext
  filter_upwards [star_coe (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul ((starRingEnd ℂ) c) (star f),
    star_coe f] with ω h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul, map_mul]

lemma sum_coe {ι : Type*} (S : Finset ι) (f : ι → Lp ℂ 4 P) :
    (∑ i ∈ S, f i : Lp ℂ 4 P) =ᵐ[P] fun ω => ∑ i ∈ S, f i ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 4 P] with ω h
    simp only [Finset.sum_empty]; rw [h]; rfl
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [ih, Lp.coeFn_add (f i) (∑ i ∈ S, f i)] with ω h1 h2
    rw [h2, Pi.add_apply, h1]

section ergodic
variable [ErgodicVAdd ℂ Ω P]

/-! ### Quartic moments of finite sums of atoms -/

lemma pow4_sum (S : Finset ℂ) (x : ℂ → ℂ) : (∑ k ∈ S, x k) * (∑ k ∈ S, x k) * (∑ k ∈ S, x k) * (∑ k ∈ S, x k)
    = ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, x k * x l * x m * x n := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

lemma IsAmp.integral4 {f : Lp ℂ 4 P} {a : ℂ → ℂ} (ha : IsAmp f a) (k l m n : ℂ) :
    ∫ ω, at4 k f ω * at4 l f ω * at4 m f ω * at4 n f ω ∂P
      = if k + l + m + n = 0 then a k * a l * a m * a n else 0 := by
  split_ifs with h
  · exact (ha.four k l m n h).symm
  · exact ((((at4_isEig k f).mul (at4_isEig l f)).mul (at4_isEig m f)).mul (at4_isEig n f)).integral_zero h

lemma integrable4 (f : Lp ℂ 4 P) (k l m n : ℂ) :
    Integrable (fun ω => at4 k f ω * at4 l f ω * at4 m f ω * at4 n f ω) P :=
  ((((at4_isEig k f).mul (at4_isEig l f)).mul (at4_isEig m f)).mul (at4_isEig n f)).integrable

/-- The quartic moment of a real finite combination of atoms. -/
theorem quartic_sum {f : Lp ℂ 4 P} {a : ℂ → ℂ} (ha : IsAmp f a) (S : Finset ℂ) (c : ℂ → ℝ)
    (hreal : star (∑ k ∈ S, (c k : ℂ) • at4 k f) = ∑ k ∈ S, (c k : ℂ) • at4 k f) :
    ‖∑ k ∈ S, (c k : ℂ) • at4 k f‖ ^ 4 = (M4 S fun k => c k * a k).re := by
  set g := ∑ k ∈ S, (c k : ℂ) • at4 k f with hg
  have hsm : ∀ᵐ ω ∂P, ∀ k ∈ S, ((c k : ℂ) • at4 k f : Lp ℂ 4 P) ω = c k * at4 k f ω := by
    refine (ae_ball_iff S.countable_toSet).2 fun k _ => ?_
    filter_upwards [Lp.coeFn_smul (c k : ℂ) (at4 k f)] with ω h
    rw [h]; rfl
  have e1 : ∀ᵐ ω ∂P, ((‖g ω‖ ^ 4 : ℝ) : ℂ) = ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S,
      (c k * c l * c m * c n : ℂ) * (at4 k f ω * at4 l f ω * at4 m f ω * at4 n f ω) := by
    filter_upwards [star_coe g, sum_coe S (fun k => (c k : ℂ) • at4 k f), hsm] with ω h1 h2 h3
    rw [hreal] at h1
    have h4 : ((‖g ω‖ ^ 4 : ℝ) : ℂ) = g ω * g ω * g ω * g ω := by
      have : ((‖g ω‖ ^ 4 : ℝ) : ℂ) = ((starRingEnd ℂ) (g ω) * g ω) * ((starRingEnd ℂ) (g ω) * g ω) := by
        rw [Complex.conj_mul']; push_cast; ring
      rw [this, ← h1]; ring
    rw [h4, show g ω = ∑ k ∈ S, (c k : ℂ) * at4 k f ω from h2.trans (Finset.sum_congr rfl h3), pow4_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => ?_
    ring
  have i4 := fun k l m n => (integrable4 f k l m n).const_mul (c k * c l * c m * c n : ℂ)
  have e2 : ((‖g‖ ^ 4 : ℝ) : ℂ) = M4 S fun k => c k * a k := by
    rw [norm4_pow, ← integral_complex_ofReal, integral_congr_ae e1, M4,
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ =>
        integrable_finsetSum _ fun n _ => i4 k l m n]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => i4 k l m n]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => i4 k l m n]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun n _ => i4 k l m n]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, ha.integral4]
    split_ifs <;> ring
  rw [← e2, Complex.ofReal_re]

/-! ### Fejér means -/

section fejer
open Classical

/-- differences -/
noncomputable def diffs (F : Finset ℂ) : Finset ℂ := (F ×ˢ F).image fun p => p.1 - p.2

lemma mem_diffs {F : Finset ℂ} {x x' : ℂ} (h : x ∈ F) (h' : x' ∈ F) : x - x' ∈ diffs F :=
  Finset.mem_image.2 ⟨(x, x'), Finset.mem_product.2 ⟨h, h'⟩, rfl⟩

lemma neg_mem_diffs {F : Finset ℂ} {k : ℂ} (h : k ∈ diffs F) : -k ∈ diffs F := by
  obtain ⟨⟨x, x'⟩, hp, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
  have := mem_diffs h2 h1
  simpa using this

lemma coef_eq_zero {F : Finset ℂ} {k : ℂ} (h : k ∉ diffs F) : coef F k = 0 := by
  unfold coef
  have : (F.filter fun x => x + k ∈ F) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_filter] at hx
    apply h
    have := mem_diffs hx.2 hx.1
    simpa using this
  rw [this]; simp

/-- the Fejér mean of `f` -/
noncomputable def fejer (F : Finset ℂ) (f : Lp ℂ 4 P) : Lp ℂ 4 P := ∑ k ∈ diffs F, (coef F k : ℂ) • at4 k f

lemma fejer_eq {F : Finset ℂ} (hF : F.Nonempty) (f : Lp ℂ 4 P) :
    fejer F f = (F.card : ℂ)⁻¹ • ∑ x ∈ F, ∑ x' ∈ F, at4 (x - x') f := by
  have hc : (F.card : ℂ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  have h1 : ∑ x ∈ F, ∑ x' ∈ F, at4 (x - x') f
      = ∑ k ∈ diffs F, ∑ x ∈ F, ∑ x' ∈ F, (if k = x - x' then (1:ℂ) else 0) • at4 k f := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' hx' => ?_
    rw [Finset.sum_eq_single (x - x')]
    · simp
    · intro k _ hk; rw [if_neg hk, zero_smul]
    · intro h; exact absurd (mem_diffs hx hx') h
  rw [h1, Finset.smul_sum, fejer]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← Finset.sum_smul]
  have h2 : ∑ x ∈ F, ∑ x' ∈ F, (if k = x - x' then (1:ℂ) else 0) = (F.card : ℂ) * (coef F k : ℂ) := by
    have h3 := congrArg Complex.ofReal (coef_count F k)
    simpa only [ofReal_sum, apply_ite Complex.ofReal, ofReal_one, ofReal_zero, ofReal_mul,
      ofReal_natCast] using h3
  rw [h2, smul_smul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

lemma fejer_real {F : Finset ℂ} (hF : F.Nonempty) {f : Lp ℂ 4 P} (hf : star f = f) :
    star (fejer F f) = fejer F f := by
  rw [fejer_eq hF, star4_smul, star4_sum]
  simp only [star4_sum]
  rw [Finset.sum_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [← at4_star, hf, neg_sub]

lemma incl_op (ν : Measure ℂ) [IsFiniteMeasure ν] {w : ℂ → ℂ} (hw : Integrable w ν) (f : Lp ℂ 4 P) :
    incl P ((R4 P).op ν w f) = (R2 P).op ν w (incl P f) := by
  have h := (incl P).integral_comp_comm ((R4 P).op_integrable hw f)
  refine h.symm.trans ?_
  rw [Rep.op]
  congr 1; funext y
  rw [map_smul, incl_equiv]

/-- Fejér means do not increase the quartic moment. -/
theorem fejer_norm_le {F : Finset ℂ} (hF : F.Nonempty) (f : Lp ℂ 4 P) : ‖fejer F f‖ ≤ ‖f‖ := by
  have h1 : ∀ r : ℝ, incl P ((R4 P).op (gam r) (kern F) f)
      = (F.card : ℂ)⁻¹ • ∑ x ∈ F, ∑ x' ∈ F, (R2 P).op (gam r) (chr (x - x')) (incl P f) := by
    intro r
    rw [incl_op _ (kern_integrable F _), Rep.op]
    have e : ∀ y, kern F y • (R2 P).U y (incl P f)
        = (F.card : ℂ)⁻¹ • ∑ x ∈ F, ∑ x' ∈ F, chr (x - x') y • (R2 P).U y (incl P f) := by
      intro y
      rw [kern, mul_smul, Finset.sum_smul]
      simp only [Finset.sum_smul]
    have i := fun x x' : ℂ => (R2 P).op_integrable (chr_integrable (gam r) (x - x')) (incl P f)
    simp only [e]
    rw [integral_smul]
    congr 1
    refine (integral_finsetSum _ fun x _ => integrable_finsetSum _ fun x' _ => i x x').trans ?_
    exact Finset.sum_congr rfl fun x _ => integral_finsetSum _ fun x' _ => i x x'
  have h2 : Tendsto (fun r : ℝ => incl P ((R4 P).op (gam r) (kern F) f)) atTop (𝓝 (incl P (fejer F f))) := by
    simp only [h1]
    rw [fejer_eq hF, map_smul, map_sum]
    simp only [map_sum, incl_at4]
    exact (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun x' _ =>
      (R2 P).tendsto_atom (x - x') (incl P f)).const_smul _
  refine norm4_le_of_tendsto h2 (c := fun r => (∫ y, ‖kern F y‖ ∂(gam r)) * ‖f‖) ?_
    fun r => (R4 P).op_norm_le _ _
  simpa using (kern_mean hF).mul_const ‖f‖

end fejer
end ergodic
end Dodecagonal
