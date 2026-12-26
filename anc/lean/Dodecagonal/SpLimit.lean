import Dodecagonal.Smoothing

/-! # Limits and derivatives in the functional calculus -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)
  {f : X} {m : ℂ → ℂ}

/-- If `h_i(D) f` converges in norm and `h_i → m` almost everywhere, then the limit is `m(D) f`. -/
theorem sp_lim {ι : Type*} {L : Filter ι} [L.NeBot] [L.IsCountablyGenerated] {h : ι → ℂ → ℂ} {w : X}
    (hm : ∀ i, MemLp (h i) 2 (R.spec f)) (hw : Tendsto (fun i => R.sp f (h i)) L (𝓝 w))
    (hp : ∀ᵐ k ∂(R.spec f), Tendsto (fun i => h i k) L (𝓝 (m k))) :
    MemLp m 2 (R.spec f) ∧ w = R.sp f m := by
  let g : ι → Lp ℂ 2 (R.spec f) := fun i => (hm i).toLp (h i)
  have hg : ∀ i, R.sp f (h i) = R.fcalc f (g i) := fun i => R.sp_def (hm i)
  simp only [hg] at hw
  have hc : IsClosed (Set.range (R.fcalc f)) := (R.fcalc f).isometry.isClosedEmbedding.isClosed_range
  obtain ⟨g₀, hg₀⟩ : w ∈ Set.range (R.fcalc f) := hc.mem_of_tendsto hw (Eventually.of_forall fun i => ⟨g i, rfl⟩)
  rw [← hg₀] at hw
  have h1 : Tendsto g L (𝓝 g₀) := ((R.fcalc f).isometry.isEmbedding.tendsto_nhds_iff).2 hw
  have h2 : TendstoInMeasure (R.spec f) (fun i => g i) L g₀ := tendstoInMeasure_of_tendsto_Lp h1
  obtain ⟨u, hu⟩ := L.exists_seq_tendsto
  have h3 : TendstoInMeasure (R.spec f) (fun i => g (u i)) atTop g₀ := fun ε hε => (h2 ε hε).comp hu
  obtain ⟨ns, hns, h4⟩ := h3.exists_seq_tendsto_ae
  have e : (g₀ : ℂ → ℂ) =ᵐ[R.spec f] m := by
    have h5 : ∀ᵐ k ∂(R.spec f), ∀ i, g (u i) k = h (u i) k := ae_all_iff.2 fun i => (hm (u i)).coeFn_toLp
    filter_upwards [h4, hp, h5] with k k1 k2 k3
    have k4 := (k2.comp hu).comp hns.tendsto_atTop
    simp only [k3] at k1
    exact tendsto_nhds_unique k1 k4
  have h6 : MemLp m 2 (R.spec f) := (Lp.memLp g₀).ae_eq e
  refine ⟨h6, ?_⟩
  rw [← hg₀, R.sp_def h6]
  congr 1
  apply Lp.ext
  filter_upwards [e, h6.coeFn_toLp] with k k1 k2
  rw [k1, k2]

/-- `b'` is the derivative of the vector `b` in direction `v`. -/
def HasD {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : Rep X) (v : ℂ) (b b' : X) : Prop :=
  HasDerivAt (fun t : ℝ => R.U (t • v) b) b' 0

lemma hasD_of_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {R : Rep X} {b : X} (h : R.Smooth b) (v : ℂ) :
    R.HasD v b (R.D v b) := by
  have := h.hasDerivAt v 0
  rwa [zero_smul, R.zero'] at this

/-- the symbol of the derivative -/
noncomputable def dsym (v k : ℂ) : ℂ := (⟪k, v⟫_ℝ : ℂ) * I

lemma dsym_continuous (v : ℂ) : Continuous (dsym v) := by unfold dsym; fun_prop

lemma slope_sp (h : MemLp m 2 (R.spec f)) (v : ℂ) (t : ℝ) :
    MemLp (fun k => (t : ℂ)⁻¹ * (ex (t • v) k * m k - m k)) 2 (R.spec f) ∧
    t⁻¹ • (R.U (t • v) (R.sp f m) - R.sp f m) = R.sp f fun k => (t : ℂ)⁻¹ * (ex (t • v) k * m k - m k) := by
  have hm1 : MemLp (fun k => ex (t • v) k * m k - m k) 2 (R.spec f) := (R.ex_mul_memLp (t • v) h).sub h
  refine ⟨hm1.const_mul _, ?_⟩
  rw [R.sp_smul hm1, R.sp_sub (R.ex_mul_memLp (t • v) h) h, R.U_sp h]
  rw [← ofReal_inv]; exact (Complex.coe_smul _ _).symm

lemma slope_lim (v k : ℂ) : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * (ex (t • v) k * m k - m k)) (𝓝[≠] 0) (𝓝 (dsym v k * m k)) := by
  have h3 := (hasDerivAt_iff_tendsto_slope_zero).1 (hasDerivAt_conj_chr' k v)
  simp only [zero_add] at h3
  refine (h3.mul_const (m k)).congr fun t => ?_
  rw [zero_smul, ex_zero, Complex.real_smul]; push_cast; ring

/-- derivatives of `m(D) f` are given by multipliers -/
theorem HasD.sp {v : ℂ} {b' : X} (h : MemLp m 2 (R.spec f)) (hd : R.HasD v (R.sp f m) b') :
    MemLp (fun k => dsym v k * m k) 2 (R.spec f) ∧ b' = R.sp f fun k => dsym v k * m k := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero).1 hd
  simp only [zero_add, zero_smul, R.zero'] at h1
  simp only [(R.slope_sp h v _).2] at h1
  exact R.sp_lim (fun t => (R.slope_sp h v t).1) h1 (Eventually.of_forall fun k => slope_lim v k)

/-- multipliers with an integrable derivative are differentiable -/
theorem hasD_sp {v : ℂ} (h : MemLp m 2 (R.spec f)) (h' : MemLp (fun k => dsym v k * m k) 2 (R.spec f)) :
    R.HasD v (R.sp f m) (R.sp f fun k => dsym v k * m k) := by
  rw [HasD, hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_smul, R.zero']
  simp only [(R.slope_sp h v _).2]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hm2 := fun t => (R.slope_sp h v t).1
  have hm3 : ∀ t : ℝ, MemLp (fun k => (t : ℂ)⁻¹ * (ex (t • v) k * m k - m k) - dsym v k * m k) 2 (R.spec f) :=
    fun t => (hm2 t).sub h'
  have e2 : ∀ t : ℝ, ‖(R.sp f fun k => (t : ℂ)⁻¹ * (ex (t • v) k * m k - m k)) - R.sp f fun k => dsym v k * m k‖ ^ 2
      = ∫ k, ‖(t : ℂ)⁻¹ * (ex (t • v) k * m k - m k) - dsym v k * m k‖ ^ 2 ∂(R.spec f) := by
    intro t
    rw [← R.sp_sub (hm2 t) h', R.norm_sp_sq (hm3 t)]
  have lim : Tendsto (fun t : ℝ => ∫ k, ‖(t : ℂ)⁻¹ * (ex (t • v) k * m k - m k) - dsym v k * m k‖ ^ 2 ∂(R.spec f))
      (𝓝[≠] 0) (𝓝 (∫ _, 0 ∂(R.spec f))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => 4 * ‖dsym v k * m k‖ ^ 2)
      (Eventually.of_forall fun t => ?_) ?_ ((h'.integrable_norm_pow (by norm_num)).const_mul 4)
      (Eventually.of_forall fun k => ?_)
    · exact ((hm2 t).sub h').aestronglyMeasurable.norm.pow 2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun k => ?_
      have ht' : (t : ℝ) ≠ 0 := ht
      rw [Real.norm_of_nonneg (by positivity)]
      have h3 : ‖(t : ℂ)⁻¹ * (ex (t • v) k * m k - m k)‖ ≤ ‖dsym v k * m k‖ := by
        have : (t : ℂ)⁻¹ * (ex (t • v) k * m k - m k) = (t : ℂ)⁻¹ * (ex (t • v) k - 1) * m k := by ring
        rw [this, dsym, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_inv, Complex.norm_real,
          Complex.norm_real]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [inv_mul_le_iff₀ (norm_pos_iff.2 ht')]
        have h4 := norm_exp_sub_one ⟪k, t • v⟫_ℝ
        rw [inner_smul_right, abs_mul] at h4
        rw [ex, inner_smul_right]; exact h4
      have h5 := (norm_sub_le ((t : ℂ)⁻¹ * (ex (t • v) k * m k - m k)) (dsym v k * m k)).trans
        (add_le_add_left h3 _)
      calc _ ≤ (‖dsym v k * m k‖ + ‖dsym v k * m k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h5 2
        _ = _ := by ring
    · have h4 := ((slope_lim (m := m) v k).sub_const (dsym v k * m k)).norm.pow 2
      rwa [sub_self, norm_zero, zero_pow two_ne_zero] at h4
  rw [integral_zero] at lim
  have h6 := lim.congr fun t => (e2 t).symm
  have h7 := h6.sqrt
  rw [Real.sqrt_zero] at h7
  refine h7.congr fun t => ?_
  rw [Real.sqrt_sq (norm_nonneg _)]

section harmonic
variable {R}

lemma HasD.sub {v : ℂ} {b c b' c' : X} (h : R.HasD v b b') (h' : R.HasD v c c') : R.HasD v (b - c) (b' - c') := by
  exact (HasDerivAt.sub h h').congr_of_eventuallyEq (Eventually.of_forall fun t => map_sub _ _ _)

lemma HasD.at {v : ℂ} {b b' : X} (h : R.HasD v b b') (t : ℝ) :
    HasDerivAt (fun t : ℝ => R.U (t • v) b) (R.U (t • v) b') t := by
  have h1 : HasDerivAt (fun s : ℝ => R.U ((s - t) • v) b) b' t := by
    have h2 : HasDerivAt (fun s : ℝ => R.U (s • v) b) b' (t - t) := by rw [sub_self]; exact h
    exact h2.comp_sub_const t t
  have h3 := ((R.U (t • v)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h1
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change R.U (s • v) b = R.U (t • v) (R.U ((s - t) • v) b)
  rw [← R.add', ← add_smul]; congr 3; ring

/-- `⟨b, ∂ᵥ² b⟩ = -‖∂ᵥ b‖²` -/
lemma HasD.inner_second {v : ℂ} {b b' b'' : X} (h : R.HasD v b b') (h' : R.HasD v b' b'') :
    ⟪b, b''⟫_ℂ = -((‖b'‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : HasDerivAt (fun t : ℝ => ⟪R.U (t • v) b, R.U (t • v) b'⟫_ℂ) (⟪R.U ((0:ℝ) • v) b, b''⟫_ℂ + ⟪b', R.U ((0:ℝ) • v) b'⟫_ℂ) 0 :=
    HasDerivAt.inner ℂ h h'
  simp only [LinearIsometry.inner_map_map, zero_smul, R.zero'] at h1
  have h2 := h1.unique (hasDerivAt_const (0:ℝ) _)
  rw [eq_neg_iff_add_eq_zero, ← h2, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- harmonic vectors are invariant -/
theorem invariant_of_harmonic {b b₁ b₂ b₁₁ b₂₂ : X} (h1 : R.HasD 1 b b₁) (h2 : R.HasD I b b₂) (h11 : R.HasD 1 b₁ b₁₁)
    (h22 : R.HasD I b₂ b₂₂) (h : b₁₁ + b₂₂ = 0) : b ∈ R.eig 0 := by
  have e : ((‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have := congrArg (fun x => ⟪b, x⟫_ℂ) h
    simp only [inner_add_right, inner_zero_right] at this
    rw [h1.inner_second h11, h2.inner_second h22] at this
    push_cast at this ⊢; linear_combination -this
  have e' : ‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 = 0 := by exact_mod_cast e
  have z1 : b₁ = 0 := by
    have : ‖b₁‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖b₁‖, sq_nonneg ‖b₂‖]
    simpa using this
  have z2 : b₂ = 0 := by
    have : ‖b₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖b₁‖, sq_nonneg ‖b₂‖]
    simpa using this
  have key : ∀ v : ℂ, R.HasD v b 0 → ∀ t : ℝ, R.U (t • v) b = b := by
    intro v hv t
    have h3 : ∀ s : ℝ, HasDerivAt (fun t : ℝ => R.U (t • v) b) 0 s := fun s => by
      have := hv.at s; rwa [map_zero] at this
    have h4 := is_const_of_deriv_eq_zero (fun s => (h3 s).differentiableAt) (fun s => (h3 s).deriv) t 0
    rw [zero_smul, R.zero'] at h4; exact h4
  rw [z1] at h1; rw [z2] at h2
  intro x
  rw [chr_zero_left, map_one, one_smul]
  have ex : x = x.re • (1:ℂ) + x.im • I := by apply Complex.ext <;> simp
  rw [ex, R.add', key I h2, key 1 h1]

end harmonic
end Rep
end Dodecagonal
