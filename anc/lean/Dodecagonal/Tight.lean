import Dodecagonal.Finite

/-! # Tightness on path space of fields with bounded elastic energy -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal InnerProductSpace

/-- the Cauchy–Schwarz inequality -/
lemma cs_real {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, a x ^ 2 ∂μ) * ∫ x, b x ^ 2 ∂μ := by
  have ia : Integrable (fun x => a x ^ 2) μ := ha.integrable_sq
  have ib : Integrable (fun x => b x ^ 2) μ := hb.integrable_sq
  have iab : Integrable (fun x => a x * b x) μ := ha.integrable_mul hb
  have h : ∀ t : ℝ, 0 ≤ (∫ x, a x ^ 2 ∂μ) * (t * t) + (2 * ∫ x, a x * b x ∂μ) * t + ∫ x, b x ^ 2 ∂μ := by
    intro t
    have h1 : 0 ≤ ∫ x, (t * a x + b x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have e : ∫ x, (t * a x + b x) ^ 2 ∂μ = ∫ x, ((t * t * a x ^ 2 + 2 * t * (a x * b x)) + b x ^ 2) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    have e2 : ∫ x, ((t * t * a x ^ 2 + 2 * t * (a x * b x)) + b x ^ 2) ∂μ
        = ∫ x, (t * t * a x ^ 2 + 2 * t * (a x * b x)) ∂μ + ∫ x, b x ^ 2 ∂μ :=
      integral_add ((ia.const_mul _).add (iab.const_mul _)) ib
    have e3 : ∫ x, (t * t * a x ^ 2 + 2 * t * (a x * b x)) ∂μ = ∫ x, t * t * a x ^ 2 ∂μ + ∫ x, 2 * t * (a x * b x) ∂μ :=
      integral_add (ia.const_mul _) (iab.const_mul _)
    rw [e, e2, e3, integral_const_mul, integral_const_mul] at h1
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

/-- the regularity weight -/
noncomputable def Rsym (k : ℂ) : ℝ := (1 + ‖k‖ ^ 2) ^ 4
lemma Rsym_continuous : Continuous Rsym := by unfold Rsym; fun_prop
lemma Rsym_nonneg (k : ℂ) : 0 ≤ Rsym k := by unfold Rsym; positivity

lemma Rsym_le (k : ℂ) : Rsym k ≤ 9 * Wsym k + 6561 := by
  have hs : 0 ≤ ‖k‖ ^ 2 := by positivity
  have hQ : Q ≤ 4 := by unfold Q; linarith [sqrt3_lt]
  have hQ0 := Q_pos
  rw [Rsym, Wsym]
  set s := ‖k‖ ^ 2
  rcases le_total s 8 with h | h
  · have h1 : (1 + s) ^ 4 ≤ 9 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 0 ≤ (1 - s) ^ 2 * (Q - s) ^ 2 := by positivity
    norm_num at h1; linarith
  · have h1 : 7 / 9 * (1 + s) ≤ s - 1 := by linarith
    have h2 : 4 / 9 * (1 + s) ≤ s - Q := by linarith
    have h3 : 7 / 9 * (1 + s) * (4 / 9 * (1 + s)) ≤ (s - 1) * (s - Q) := mul_le_mul h1 h2 (by linarith) (by linarith)
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 : (1 - s) ^ 2 * (Q - s) ^ 2 = ((s - 1) * (s - Q)) ^ 2 := by ring
    rw [h5]
    nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + s) 4]

section rep
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

lemma l2_norm_sq (g : Lp ℂ 2 P) : ‖g‖ ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂P := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g
  rw [inner2] at h1
  have h2 : ∫ ω, (starRingEnd ℂ) (g ω) * g ω ∂P = ((∫ ω, ‖g ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; rw [Complex.conj_mul']; push_cast; rfl)
  rw [h2] at h1
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]; exact h1.symm

lemma elastic_of_lt (hf : MemLp f 4 P) (h : ∫⁻ k, ENNReal.ofReal (Rsym k) ∂(spm P f) ≠ ∞) : Elastic hf := by
  rw [spm_eq hf] at h
  have hc : Continuous fun k : ℂ => (((1 + ‖k‖ ^ 2) ^ 2 : ℝ) : ℂ) := by fun_prop
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  have hi : Integrable Rsym (specF (toL4 hf)) :=
    (lintegral_ofReal_ne_top_iff_integrable Rsym_continuous.aestronglyMeasurable (Eventually.of_forall Rsym_nonneg)).1 h
  refine hi.congr (Eventually.of_forall fun k => ?_)
  simp only [Complex.norm_real, Rsym]
  rw [Real.norm_of_nonneg (by positivity)]; ring

lemma lintegral_Rsym_le (hf : MemLp f 4 P) :
    ∫⁻ k, ENNReal.ofReal (Rsym k) ∂(spm P f) ≤ 9 * elast P f + ENNReal.ofReal (6561 * ∫ ω, f ω ^ 2 ∂P) := by
  have h1 : ∫⁻ k, ENNReal.ofReal (Rsym k) ∂(spm P f) ≤ ∫⁻ k, (9 * ENNReal.ofReal (Wsym k) + ENNReal.ofReal 6561) ∂(spm P f) := by
    refine lintegral_mono fun k => ?_
    refine (ENNReal.ofReal_le_ofReal (Rsym_le k)).trans ?_
    rw [ENNReal.ofReal_add (by have := Wsym_nonneg k; positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine h1.trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (Wsym_continuous.measurable.ennreal_ofReal), lintegral_const,
    elast, spm_eq hf]
  congr 1
  have h2 : (specF (toL4 hf)) Set.univ = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) := by
    rw [← m2_eq hf, ← (R2 P).spec_univ, ofReal_measureReal]; rfl
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]

/-- the representation behind the path model -/
lemma field_rep (hf : MemLp f 4 P) (hL : Elastic hf) : ∃ g : Ω → ℝ, Measurable g ∧ Integrable g P ∧
    ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P ≤ ∫⁻ k, ENNReal.ofReal (Rsym k) ∂(spm P f) ∧
    ∀ᵐ ω ∂P, f ω = ∫ y, Kr y * g (y +ᵥ ω) := by
  let F := incl P (toL4 hf)
  let ψ : Lp ℂ 2 P := (R2 P).sp F fun k : ℂ => (((1 + ‖k‖ ^ 2) ^ 2 : ℝ) : ℂ)
  have hK : Integrable fun y => (Kr y : ℂ) := Kr_integrable.ofReal
  have h1 : (R2 P).op volume (fun y => (Kr y : ℂ)) ψ = F := by
    rw [(R2 P).op_sp hK hL]
    have e : (fun k : ℂ => Rep.ft volume (fun y => (Kr y : ℂ)) k * (((1 + ‖k‖ ^ 2) ^ 2 : ℝ) : ℂ)) = fun _ => 1 := by
      funext k
      rw [Kr_ft, ← ofReal_mul, inv_mul_cancel₀ (by positivity), ofReal_one]
    rw [e, (R2 P).sp_one]
  let g : Ω → ℝ := fun ω => (ψ ω).re
  have hg : Measurable g := Complex.measurable_re.comp (Lp.stronglyMeasurable ψ).measurable
  have hψ : Integrable (ψ : Ω → ℂ) P := (Lp.memLp ψ).integrable (by norm_num)
  refine ⟨g, hg, hψ.re, ?_, ?_⟩
  · have e1 : ‖ψ‖ ^ 2 = ∫ k, Rsym k ∂((R2 P).spec F) := by
      rw [(R2 P).norm_sp_sq hL]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only [Complex.norm_real, Rsym]
      rw [Real.norm_of_nonneg (by positivity)]; ring
    have hi : Integrable Rsym ((R2 P).spec F) := by
      have := hL.integrable_norm_pow (p := 2) (by norm_num)
      refine this.congr (Eventually.of_forall fun k => ?_)
      simp only [Complex.norm_real, Rsym]
      rw [Real.norm_of_nonneg (by positivity)]; ring
    calc ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (‖ψ ω‖ ^ 2) ∂P := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      _ = ENNReal.ofReal (∫ ω, ‖ψ ω‖ ^ 2 ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal ((Lp.memLp ψ).integrable_norm_pow (by norm_num)) (Eventually.of_forall fun _ => by positivity)]
      _ = ENNReal.ofReal (‖ψ‖ ^ 2) := by rw [l2_norm_sq]
      _ = _ := by
          rw [e1, spm_eq hf, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall Rsym_nonneg)]; rfl
  · have h2 := op_coe (P := P) hK ψ
    rw [h1] at h2
    have h3 := (orbit_integrable (P := P) hK hψ).prod_left_ae
    filter_upwards [h2, incl_coe (toL4 hf), toL4_coe hf, h3] with ω g1 g2 g3 g5
    have g6 : (f ω : ℂ) = ∫ y, (Kr y : ℂ) * ψ (y +ᵥ ω) := by rw [← g1, g2, g3]
    have g7 := congrArg Complex.re g6
    rw [ofReal_re] at g7
    rw [g7]
    refine (integral_re g5).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    rfl

end rep

/-! ### A compact set of functions -/

lemma kr_sq_le (x y : ℂ) {R : ℝ} (hx : ‖x‖ ≤ R) : Kr (y - x) ^ 2 / Wt y ≤ Real.exp R * Wt y := by
  have h0 := Kr_nonneg (y - x)
  have h1 := pow_le_pow_left₀ h0 (Kr_le (y - x)) 2
  rw [div_le_iff₀ (Wt_pos y)]
  refine h1.trans ?_
  rw [Wt, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  push_cast; linarith

lemma kr_diff_le (x x' y : ℂ) {R : ℝ} (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R) :
    (Kr (y - x) - Kr (y - x')) ^ 2 / Wt y ≤ 4 * Real.exp R * Wt y := by
  have h1 := kr_sq_le x y hx
  have h2 := kr_sq_le x' y hx'
  have h3 : (Kr (y - x) - Kr (y - x')) ^ 2 / Wt y ≤ 2 * (Kr (y - x) ^ 2 / Wt y) + 2 * (Kr (y - x') ^ 2 / Wt y) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Kr (y - x) + Kr (y - x'))]) (Wt_pos y).le
  linarith

lemma kr_cont (x : ℂ) : Continuous fun y => Kr (y - x) := Kr_continuous.comp (continuous_id.sub continuous_const)

lemma Wt_ne (y : ℂ) : Wt y ≠ 0 := (Wt_pos y).ne'

/-- bound for the values -/
noncomputable def cx (x : ℂ) : ℝ := ∫ y, Kr (y - x) ^ 2 / Wt y
/-- bound for the increments -/
noncomputable def rhox (x x' : ℂ) : ℝ := ∫ y, (Kr (y - x) - Kr (y - x')) ^ 2 / Wt y

lemma rhox_int (x x' : ℂ) : Integrable fun y => (Kr (y - x) - Kr (y - x')) ^ 2 / Wt y := by
  refine (Wt_integrable.const_mul (4 * Real.exp (max ‖x‖ ‖x'‖))).mono'
    ((((kr_cont x).sub (kr_cont x')).pow 2).div₀ Wt_continuous Wt_ne).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Wt_pos y).le)]
  exact kr_diff_le x x' y (le_max_left _ _) (le_max_right _ _)

lemma cx_int (x : ℂ) : Integrable fun y => Kr (y - x) ^ 2 / Wt y := by
  refine (Wt_integrable.const_mul (Real.exp ‖x‖)).mono'
    (((kr_cont x).pow 2).div₀ Wt_continuous Wt_ne).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Wt_pos y).le)]
  exact kr_sq_le x y le_rfl

lemma rhox_tendsto (x : ℂ) : Tendsto (rhox x) (𝓝 x) (𝓝 0) := by
  have h0 : rhox x x = 0 := by simp [rhox]
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => 4 * Real.exp (‖x‖ + 1) * Wt y) ?_ ?_
    (Wt_integrable.const_mul _) ?_
  · exact Eventually.of_forall fun x' => (rhox_int x x').aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x one_pos] with x' hx'
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Wt_pos y).le)]
    refine kr_diff_le x x' y (by linarith) ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have : ‖x'‖ ≤ ‖x' - x‖ + ‖x‖ := by simpa using norm_add_le (x' - x) x
    linarith
  · refine Eventually.of_forall fun y => ?_
    have h1 : Continuous fun x' => (Kr (y - x) - Kr (y - x')) ^ 2 / Wt y :=
      ((continuous_const.sub (Kr_continuous.comp (continuous_const.sub continuous_id))).pow 2).div_const _
    exact h1.tendsto x

/-- functions with a fixed modulus of continuity -/
def Kom (M : ℝ) : Set Path := {g | ∀ x, g x ^ 2 ≤ M * cx x ∧ ∀ x', (g x - g x') ^ 2 ≤ M * rhox x x'}

theorem Kom_compact (M : ℝ) (hM : 0 ≤ M) : IsCompact (Kom M) := by
  have hc : IsCompact {φ : ℂ → ℝ | ∀ x, φ x ^ 2 ≤ M * cx x ∧ ∀ x', (φ x - φ x') ^ 2 ≤ M * rhox x x'} := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun x : ℂ => (isCompact_Icc : IsCompact (Set.Icc (-√(M * cx x)) (√(M * cx x))))) ?_ ?_
    · have e : {φ : ℂ → ℝ | ∀ x, φ x ^ 2 ≤ M * cx x ∧ ∀ x', (φ x - φ x') ^ 2 ≤ M * rhox x x'}
          = ⋂ x, ({φ : ℂ → ℝ | φ x ^ 2 ≤ M * cx x} ∩ ⋂ x', {φ : ℂ → ℝ | (φ x - φ x') ^ 2 ≤ M * rhox x x'}) := by
        ext φ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
      rw [e]
      exact isClosed_iInter fun x => (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_iInter fun x' => isClosed_le (by fun_prop) continuous_const)
    · intro φ h x _
      exact Set.mem_Icc.2 (abs_le.1 (Real.abs_le_sqrt (h x).1))
  refine ArzelaAscoli.isCompact_of_equicontinuous (X := ℂ) (α := ℝ) (Kom M) ?_ ?_
  · refine IsCompact.of_isClosed_subset hc ?_ ?_
    · have e : ContinuousMap.toFun '' (Kom M : Set C(ℂ, ℝ)) = {φ : ℂ → ℝ | ∀ x, φ x ^ 2 ≤ M * cx x ∧ ∀ x', (φ x - φ x') ^ 2 ≤ M * rhox x x'} := by
        ext φ
        constructor
        · rintro ⟨g, hg, rfl⟩; exact hg
        · intro h
          have hcont : Continuous φ := by
            refine continuous_iff_continuousAt.2 fun x => ?_
            have h1 : Tendsto (fun x' => (φ x - φ x') ^ 2) (𝓝 x) (𝓝 0) := by
              have h2 := (rhox_tendsto x).const_mul M
              rw [mul_zero] at h2
              exact squeeze_zero (fun _ => sq_nonneg _) (fun x' => (h x).2 x') h2
            have h3 : Tendsto (fun x' => |φ x - φ x'|) (𝓝 x) (𝓝 0) := by
              have := (Real.continuous_sqrt.tendsto 0).comp h1
              rw [Real.sqrt_zero] at this
              refine this.congr fun x' => ?_
              simp only [Function.comp]; rw [Real.sqrt_sq_eq_abs]
            have h4 : Tendsto (fun x' => φ x - φ x') (𝓝 x) (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero _).2 h3
            have h5 := h4.const_sub (φ x)
            rw [sub_zero] at h5
            refine h5.congr fun x' => ?_
            ring
          exact ⟨⟨φ, hcont⟩, h, rfl⟩
      rw [e]; exact hc.isClosed
    · rintro _ ⟨g, hg, rfl⟩; exact hg
  · intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have h2 := (rhox_tendsto x₀).const_mul M
    rw [mul_zero] at h2
    filter_upwards [h2.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2))] with x hx g
    have h3 := (g.2 x₀).2 x
    rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt h3 hx) hε.le

/-! ### Tightness -/

/-- the size of a sample function -/
noncomputable def Ssz (g : Path → ℝ) (ω : Path) : ℝ≥0∞ := ∫⁻ y : ℂ, ENNReal.ofReal (Wt y * g (y +ᵥ ω) ^ 2)

lemma mem_Kom {g : Path → ℝ} (hg : Measurable g) {ω : Path} (h1 : ∀ x, ω x = ∫ y, Kr (y - x) * g (y +ᵥ ω)) {M : ℝ}
    (hM : 0 ≤ M) (h2 : Ssz g ω ≤ ENNReal.ofReal M) : ω ∈ Kom M := by
  have hmeas : Measurable fun y : ℂ => g (y +ᵥ ω) := orbit_meas hg ω
  set b : ℂ → ℝ := fun y => √(Wt y) * g (y +ᵥ ω) with hb
  have hbm : Measurable b := (Real.continuous_sqrt.comp Wt_continuous).measurable.mul hmeas
  have hb2 : ∀ y, b y ^ 2 = Wt y * g (y +ᵥ ω) ^ 2 := fun y => by rw [hb]; simp only; rw [mul_pow, Real.sq_sqrt (Wt_pos y).le]
  have hbi : Integrable (fun y => b y ^ 2) := by
    refine (lintegral_ofReal_ne_top_iff_integrable (hbm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _)).1 ?_
    simp only [hb2]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  have hbL : MemLp b 2 := (memLp_two_iff_integrable_sq hbm.aestronglyMeasurable).2 hbi
  have hbM : ∫ y, b y ^ 2 ≤ M := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hbi.aestronglyMeasurable]
    simp only [hb2]
    exact ENNReal.toReal_le_of_le_ofReal hM h2
  have key : ∀ a : ℂ → ℝ, Continuous a → Integrable (fun y => a y ^ 2 / Wt y) → (∫ y, a y * g (y +ᵥ ω)) ^ 2 ≤ M * ∫ y, a y ^ 2 / Wt y := by
    intro a ha hi
    have hW : ∀ y, √(Wt y) ≠ 0 := fun y => (Real.sqrt_pos.2 (Wt_pos y)).ne'
    have e2 : ∀ y, (a y / √(Wt y)) ^ 2 = a y ^ 2 / Wt y := fun y => by rw [div_pow, Real.sq_sqrt (Wt_pos y).le]
    have hac : Continuous fun y => a y / √(Wt y) := ha.div₀ (Real.continuous_sqrt.comp Wt_continuous) hW
    have haL : MemLp (fun y => a y / √(Wt y)) 2 :=
      (memLp_two_iff_integrable_sq hac.aestronglyMeasurable).2 (by simpa only [e2] using hi)
    have h := cs_real haL hbL
    have e1 : ∫ y, a y / √(Wt y) * b y = ∫ y, a y * g (y +ᵥ ω) :=
      integral_congr_ae (Eventually.of_forall fun y => by
        simp only [hb]; rw [← mul_assoc, div_mul_cancel₀ _ (hW y)])
    rw [e1] at h
    simp only [e2] at h
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hbM (integral_nonneg fun y => div_nonneg (sq_nonneg _) (Wt_pos y).le)
  -- integrability of the representation
  have hint : ∀ x, Integrable fun y => Kr (y - x) * g (y +ᵥ ω) := by
    intro x
    have hW : ∀ y, √(Wt y) ≠ 0 := fun y => (Real.sqrt_pos.2 (Wt_pos y)).ne'
    have hac : Continuous fun y => Kr (y - x) / √(Wt y) := (kr_cont x).div₀ (Real.continuous_sqrt.comp Wt_continuous) hW
    have haL : MemLp (fun y => Kr (y - x) / √(Wt y)) 2 := by
      refine (memLp_two_iff_integrable_sq hac.aestronglyMeasurable).2 ((cx_int x).congr (Eventually.of_forall fun y => ?_))
      simp only; rw [div_pow, Real.sq_sqrt (Wt_pos y).le]
    refine (haL.integrable_mul hbL).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.mul_apply, hb]; rw [← mul_assoc, div_mul_cancel₀ _ (hW y)]
  intro x
  refine ⟨by rw [h1]; exact key _ (kr_cont x) (cx_int x), fun x' => ?_⟩
  rw [h1, h1, ← integral_sub (hint x) (hint x')]
  have := key (fun y => Kr (y - x) - Kr (y - x')) ((kr_cont x).sub (kr_cont x')) (rhox_int x x')
  refine le_trans (le_of_eq ?_) this
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

lemma Ssz_lintegral {P : Measure Path} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Path P] {g : Path → ℝ} (hg : Measurable g) :
    ∫⁻ ω, Ssz g ω ∂P = ENNReal.ofReal (∫ y, Wt y) * ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P := by
  have hm : Measurable fun z : Path × ℂ => ENNReal.ofReal (Wt z.2 * g (z.2 +ᵥ z.1) ^ 2) :=
    ((Wt_continuous.measurable.comp measurable_snd).mul
      ((hg.comp (MeasurableVAdd₂.measurable_vadd.comp measurable_swap)).pow_const 2)).ennreal_ofReal
  unfold Ssz
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 : ∀ y : ℂ, ∫⁻ ω, ENNReal.ofReal (Wt y * g (y +ᵥ ω) ^ 2) ∂P = ENNReal.ofReal (Wt y) * ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P := by
    intro y
    have h2 : ∀ ω, ENNReal.ofReal (Wt y * g (y +ᵥ ω) ^ 2) = ENNReal.ofReal (Wt y) * ENNReal.ofReal (g (y +ᵥ ω) ^ 2) := fun ω =>
      ENNReal.ofReal_mul (Wt_pos y).le
    simp only [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact (mp_vadd P y).lintegral_comp (hg.pow_const 2).ennreal_ofReal
  simp only [h1]
  rw [lintegral_mul_const _ Wt_continuous.measurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal Wt_integrable (Eventually.of_forall fun y => (Wt_pos y).le)]

/-- **Tightness.** -/
theorem path_tight {𝒮 : Set (ProbabilityMeasure Path)} {K : ℝ} (h : ∀ P ∈ 𝒮, VAddInvariantMeasure ℂ Path (P : Measure Path) ∧
    MemLp Path.f₀ 4 (P : Measure Path) ∧ ∫⁻ k, ENNReal.ofReal (Rsym k) ∂(spm (P : Measure Path) Path.f₀) ≤ ENNReal.ofReal K) :
    IsTightMeasureSet {((P : ProbabilityMeasure Path) : Measure Path) | P ∈ 𝒮} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  set A := ENNReal.ofReal (∫ y, Wt y) * ENNReal.ofReal K with hA
  have hAt : A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  by_cases hεt : ε = ∞
  · exact ⟨∅, isCompact_empty, fun _ _ => by rw [hεt]; exact le_top⟩
  -- choose the level
  set M : ℝ := (A / ε).toReal + 1 with hM
  have hM0 : 0 < M := by positivity
  have hAε : A / ε ≠ ∞ := ENNReal.div_ne_top hAt hε.ne'
  refine ⟨Kom M, Kom_compact M hM0.le, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨i1, h4, hK⟩ := h P hP
  have hel := elastic_of_lt h4 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK)
  obtain ⟨g, hg, hgi, hg2, hrep⟩ := field_rep h4 hel
  have hall : ∀ᵐ ω ∂(P : Measure Path), ∀ x : ℂ, ω x = ∫ y, Kr (y - x) * g (y +ᵥ ω) := by
    filter_upwards [ae_orbit hrep, ae_good hgi] with ω h1 h2
    have h3 : (fun x : ℂ => ω x) =ᵐ[volume] fun x => pf g ω x := by
      filter_upwards [h1] with x hx
      rw [← Path.f₀_vadd, hx]
      have := pf_shift g x ω 0
      rw [zero_add] at this
      rw [← this, pf]; simp only [sub_zero]
    intro x
    exact congrFun ((Continuous.ae_eq_iff_eq volume (map_continuous ω) (pf_continuous hg h2)).1 h3) x
  have hsub : (P : Measure Path) (Kom M)ᶜ ≤ (P : Measure Path) {ω | ENNReal.ofReal M ≤ Ssz g ω} := by
    refine measure_mono_ae ?_
    filter_upwards [hall] with ω h1 h2
    by_contra h3
    exact h2 (mem_Kom hg h1 hM0.le (not_le.1 h3).le)
  have hSm : Measurable (Ssz g) := by
    have hm : Measurable fun z : Path × ℂ => ENNReal.ofReal (Wt z.2 * g (z.2 +ᵥ z.1) ^ 2) :=
      ((Wt_continuous.measurable.comp measurable_snd).mul
        ((hg.comp (MeasurableVAdd₂.measurable_vadd.comp measurable_swap)).pow_const 2)).ennreal_ofReal
    exact hm.lintegral_prod_right'
  have hmark := mul_meas_ge_le_lintegral (μ := (P : Measure Path)) hSm (ENNReal.ofReal M)
  rw [Ssz_lintegral hg] at hmark
  have h5 : ENNReal.ofReal M * (P : Measure Path) (Kom M)ᶜ ≤ A :=
    ((by gcongr : ENNReal.ofReal M * (P : Measure Path) (Kom M)ᶜ ≤ _).trans hmark).trans (by rw [hA]; gcongr; exact hg2.trans hK)
  have h6 : A ≤ ENNReal.ofReal M * ε := by
    have : A / ε ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal hAε]; exact ENNReal.ofReal_le_ofReal (by rw [hM]; linarith)
    exact (ENNReal.div_le_iff hε.ne' hεt).1 this
  have hMne : ENNReal.ofReal M ≠ 0 := by simpa using hM0
  exact (ENNReal.mul_le_mul_iff_right hMne ENNReal.ofReal_ne_top).1 (h5.trans h6)

end Dodecagonal
