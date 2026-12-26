import Mathlib

/-! # Lemma 8.3: extending a positive block matrix from one point -/

namespace Dodecagonal
open Matrix Filter Topology

/-- the symmetric matrix `(g₀, xᵀ; x, G)` -/
def blk (g₀ : ℝ) (x : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => g₀) (Matrix.of fun _ j => x j) (Matrix.of fun i _ => x i) G

lemma blk_mulVec (g₀ : ℝ) (x : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (y : Fin 3 → ℝ) :
    blk g₀ x G *ᵥ Sum.elim (fun _ => s) y = Sum.elim (fun _ => g₀ * s + x ⬝ᵥ y) (s • x + G *ᵥ y) := by
  rw [blk, fromBlocks_mulVec]
  congr 1
  · funext i; simp [mulVec, dotProduct]
  · funext i; simp [mulVec, dotProduct, mul_comm]
lemma blk_form (g₀ : ℝ) (x : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (y : Fin 3 → ℝ) :
    Sum.elim (fun _ => s) y ⬝ᵥ (blk g₀ x G *ᵥ Sum.elim (fun _ => s) y) = g₀ * s ^ 2 + 2 * s * (x ⬝ᵥ y) + y ⬝ᵥ (G *ᵥ y) := by
  rw [blk_mulVec, sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_smul, dotProduct_comm y x]
  simp [dotProduct]; ring
lemma sum_eta (w : Unit ⊕ Fin 3 → ℝ) : w = Sum.elim (fun _ => w (Sum.inl ())) fun j => w (Sum.inr j) := by
  funext i; rcases i with ⟨⟩ | j <;> rfl
lemma blk_psd {g₀ : ℝ} (hg : 0 < g₀) {x : Fin 3 → ℝ} {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.IsSymm) (h : ∀ y, (x ⬝ᵥ y) ^ 2 / g₀ ≤ y ⬝ᵥ (G *ᵥ y)) : (blk g₀ x G).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · rw [blk, IsHermitian, fromBlocks_conjTranspose]
    congr 1
    all_goals first | (ext i j; simp) | exact hG
  · rw [star_trivial, sum_eta w, blk_form]
    have h1 := h fun j => w (Sum.inr j)
    set y := fun j => w (Sum.inr j)
    set s := w (Sum.inl ())
    have e : g₀ * s ^ 2 + 2 * s * (x ⬝ᵥ y) + (x ⬝ᵥ y) ^ 2 / g₀ = g₀ * (s + (x ⬝ᵥ y) / g₀) ^ 2 := by field_simp; ring
    have := mul_nonneg hg.le (sq_nonneg (s + (x ⬝ᵥ y) / g₀))
    linarith

/-- second order Taylor bound -/
lemma taylor2 {g : ℝ → ℝ} {τ₀ : ℝ} (hg : ContDiffAt ℝ 2 g τ₀) : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ τ in 𝓝 τ₀, |g τ - g τ₀ - (τ - τ₀) * deriv g τ₀| ≤ c * (τ - τ₀) ^ 2 := by
  have h1 : ContDiffAt ℝ 1 (deriv g) τ₀ := by
    have h := (hg.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => (fderiv_apply_one_eq_deriv).symm)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have h2 : ∀ᶠ τ in 𝓝 τ₀, DifferentiableAt ℝ g τ := (hg.eventually (by simp)).mono fun τ h => h.differentiableAt (by simp)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht h2)
  refine ⟨K, K.2, Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun τ hτ => ?_⟩⟩
  have hseg : segment ℝ τ₀ τ ⊆ Metric.ball τ₀ ε := (convex_ball τ₀ ε).segment_subset (Metric.mem_ball_self hε) hτ
  have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ => g τ - (τ - τ₀) * deriv g τ₀) (f' := fun s => deriv g s - deriv g τ₀) (C := K * |τ - τ₀|) (s := segment ℝ τ₀ τ)
    (x := τ₀) (y := τ) (fun s hs => by
      have h4 := (hb (hseg hs)).2
      have h5 : DifferentiableAt ℝ g s := h4
      have := h5.hasDerivAt.sub (((hasDerivAt_id s).sub_const τ₀).mul_const (deriv g τ₀))
      simp only [one_mul] at this
      exact this.hasDerivWithinAt) (fun s hs => by
      have h4 := (hb (hseg hs)).1
      have h5 := hK.dist_le_mul s h4 τ₀ (mem_of_mem_nhds ht)
      rw [Real.dist_eq, Real.dist_eq] at h5
      rw [Real.norm_eq_abs]
      refine h5.trans (mul_le_mul_of_nonneg_left ?_ K.2)
      have := norm_sub_le_of_mem_segment hs
      simpa [abs_sub_comm] using this) (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  simp only [Real.norm_eq_abs, sub_self, zero_mul, sub_zero] at h3
  have e : g τ - g τ₀ - (τ - τ₀) * deriv g τ₀ = g τ - (τ - τ₀) * deriv g τ₀ - g τ₀ := by ring
  rw [e]
  refine h3.trans (le_of_eq ?_)
  rw [mul_assoc, ← sq, sq_abs]
lemma taylor1 {g : ℝ → ℝ} {τ₀ : ℝ} (hg : ContDiffAt ℝ 2 g τ₀) : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ τ in 𝓝 τ₀, |g τ - g τ₀| ≤ c * |τ - τ₀| := by
  obtain ⟨K, t, ht, hK⟩ := (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  refine ⟨K, K.2, ?_⟩
  filter_upwards [ht] with τ hτ
  exact hK.dist_le_mul τ hτ τ₀ (mem_of_mem_nhds ht)

/-- a bound for bilinear forms -/
lemma form_le {A : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ} (h : ∀ i j, |A i j| ≤ c) (y z : Fin 3 → ℝ) : |y ⬝ᵥ (A *ᵥ z)| ≤ 9 * c * (‖y‖ * ‖z‖) := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0 0)
  have h1 : ∀ i j, |y i * (A i j * z j)| ≤ c * (‖y‖ * ‖z‖) := fun i j => by
    rw [abs_mul, abs_mul]
    have a1 := norm_le_pi_norm y i
    have a2 := norm_le_pi_norm z j
    rw [Real.norm_eq_abs] at a1 a2
    calc |y i| * (|A i j| * |z j|) ≤ ‖y‖ * (c * ‖z‖) := mul_le_mul a1 (mul_le_mul (h i j) a2 (abs_nonneg _) hc) (by positivity) (norm_nonneg _)
      _ = _ := by ring
  have e : y ⬝ᵥ (A *ᵥ z) = ∑ i, ∑ j, y i * (A i j * z j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h1 i j)).trans ?_
  simp; linarith

lemma combine {α d Z l c4 A B D : ℝ} (hl : 0 < l) (p1 : 2 * c4 ^ 2 / l * d ^ 2 ≤ A) (p2 : |B| ≤ c4 * |d| * Z) (p3 : l / 2 * Z ^ 2 ≤ D) : 0 ≤ α ^ 2 * A + 2 * α * B + D := by
  have q1 := mul_le_mul_of_nonneg_left p1 (sq_nonneg α)
  have q2 : -(2 * |α| * (c4 * |d| * Z)) ≤ 2 * α * B := by
    have a1 : |2 * α * B| ≤ 2 * |α| * (c4 * |d| * Z) := by
      rw [abs_mul, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left p2 (by positivity)
    exact (abs_le.1 a1).1
  have q3 : 0 ≤ α ^ 2 * (2 * c4 ^ 2 / l * d ^ 2) - 2 * |α| * (c4 * |d| * Z) + l / 2 * Z ^ 2 := by
    have e1 : α ^ 2 * (2 * c4 ^ 2 / l * d ^ 2) - 2 * |α| * (c4 * |d| * Z) + l / 2 * Z ^ 2 = (2 * c4 * (|α| * |d|) - l * Z) ^ 2 / (2 * l) := by
      rw [← sq_abs α, ← sq_abs d]; field_simp; ring
    rw [e1]; positivity
  linarith
/-- the expansion of `yᵀ G y - (x·y)²/g₀` for `y = α v + z` -/
lemma expand {G : Matrix (Fin 3) (Fin 3) ℝ} (hs : G.IsSymm) (x v z : Fin 3 → ℝ) (α g₀ : ℝ) :
    (α • v + z) ⬝ᵥ (G *ᵥ (α • v + z)) - (x ⬝ᵥ (α • v + z)) ^ 2 / g₀ = α ^ 2 * (v ⬝ᵥ (G *ᵥ v) - (x ⬝ᵥ v) ^ 2 / g₀) + 2 * α * (v ⬝ᵥ (G *ᵥ z) - (x ⬝ᵥ v) * (x ⬝ᵥ z) / g₀)
      + (z ⬝ᵥ (G *ᵥ z) - (x ⬝ᵥ z) ^ 2 / g₀) := by
  have hsym : z ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ z) := by
    have h6 : v ᵥ* G = G *ᵥ v := by conv_rhs => rw [← hs, mulVec_transpose]
    rw [dotProduct_mulVec v, h6, dotProduct_comm]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
  ring

/-- **Lemma 8.3.** Let `G(τ)` be a symmetric `3 × 3` matrix, twice continuously differentiable at `τ₀` (in particular if it is smooth), `g₀ > 0` and `x₀ ∈ ℝ³`,
such that the block matrix `(g₀, x₀ᵀ; x₀, G(τ₀))` is positive semidefinite with kernel spanned by `(1, v)`. Then there is a quadratic polynomial `x(τ)` with `x(τ₀) = x₀`
such that `(g₀, x(τ)ᵀ; x(τ), G(τ))` is positive semidefinite for `τ` near `τ₀`. -/
theorem lemma_8_3 {G : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {τ₀ g₀ : ℝ} {x₀ v : Fin 3 → ℝ} (hG : ∀ i j, ContDiffAt ℝ 2 (fun τ => G τ i j) τ₀) (hs : ∀ τ, (G τ).IsSymm)
    (hg : 0 < g₀) (hp : (blk g₀ x₀ (G τ₀)).PosSemidef) (hk : LinearMap.ker (Matrix.toLin' (blk g₀ x₀ (G τ₀))) = Submodule.span ℝ {Sum.elim (fun _ => 1) v}) :
    ∃ x₁ x₂ : Fin 3 → ℝ, ∀ᶠ τ in 𝓝 τ₀, (blk g₀ (x₀ + (τ - τ₀) • x₁ + (τ - τ₀) ^ 2 • x₂) (G τ)).PosSemidef := by
  -- the kernel vector
  have hv0 : blk g₀ x₀ (G τ₀) *ᵥ Sum.elim (fun _ => 1) v = 0 := by
    have : Sum.elim (fun _ => 1) v ∈ LinearMap.ker (Matrix.toLin' (blk g₀ x₀ (G τ₀))) := by rw [hk]; exact Submodule.mem_span_singleton_self _
    simpa using this
  rw [blk_mulVec] at hv0
  have hv1 : g₀ + x₀ ⬝ᵥ v = 0 := by have := congrFun hv0 (Sum.inl ()); simpa using this
  have hv2 : x₀ + G τ₀ *ᵥ v = 0 := by funext j; have := congrFun hv0 (Sum.inr j); simpa using this
  have hvne : v ≠ 0 := by rintro rfl; simp at hv1; exact hg.ne' hv1
  set V := v ⬝ᵥ v with hV
  have hV0 : 0 < V := by
    have : V ≠ 0 := fun h => hvne (dotProduct_self_eq_zero.1 h)
    exact lt_of_le_of_ne (by rw [hV]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm this)
  -- the form `S₀` is positive on the complement of `v`
  set S0 : (Fin 3 → ℝ) → ℝ := fun z => z ⬝ᵥ (G τ₀ *ᵥ z) - (x₀ ⬝ᵥ z) ^ 2 / g₀ with hS0
  have hpos : ∀ z, z ≠ 0 → v ⬝ᵥ z = 0 → 0 < S0 z := by
    intro z hz hvz
    set w : Unit ⊕ Fin 3 → ℝ := Sum.elim (fun _ => -(x₀ ⬝ᵥ z) / g₀) z with hw
    have e : w ⬝ᵥ (blk g₀ x₀ (G τ₀) *ᵥ w) = S0 z := by rw [hw, blk_form, hS0]; field_simp; ring
    have h1 : 0 ≤ S0 z := by rw [← e]; have := hp.dotProduct_mulVec_nonneg w; rwa [star_trivial] at this
    refine lt_of_le_of_ne h1 fun h => hz ?_
    have h2 : blk g₀ x₀ (G τ₀) *ᵥ w = 0 := by
      refine hp.dotProduct_mulVec_zero_iff.1 ?_
      rw [star_trivial, e]; exact h.symm
    have h3 : w ∈ LinearMap.ker (Matrix.toLin' (blk g₀ x₀ (G τ₀))) := by simpa using h2
    rw [hk, Submodule.mem_span_singleton] at h3
    obtain ⟨c, hc⟩ := h3
    have h4 : z = c • v := by funext j; have := congrFun hc (Sum.inr j); simpa [hw] using this.symm
    rw [h4, dotProduct_smul, smul_eq_mul] at hvz
    rcases mul_eq_zero.1 hvz with h5 | h5
    · rw [h4, h5, zero_smul]
    · exact absurd h5 hV0.ne'
  have hcts : Continuous S0 := by simp only [hS0, dotProduct, mulVec]; fun_prop
  obtain ⟨l, hl, hS⟩ : ∃ l : ℝ, 0 < l ∧ ∀ z, v ⬝ᵥ z = 0 → l * ‖z‖ ^ 2 ≤ S0 z := by
    set U := Metric.sphere (0 : Fin 3 → ℝ) 1 ∩ {z | v ⬝ᵥ z = 0} with hU
    have hUc : IsCompact U := (isCompact_sphere _ _).inter_right (isClosed_eq (f := fun z : Fin 3 → ℝ => v ⬝ᵥ z) (g := fun _ => 0) (by simp only [dotProduct]; fun_prop) continuous_const)
    have hsc : ∀ z, z ≠ 0 → v ⬝ᵥ z = 0 → ‖z‖⁻¹ • z ∈ U := fun z hz hvz => by
      refine ⟨?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
      · change v ⬝ᵥ (‖z‖⁻¹ • z) = 0; rw [dotProduct_smul, hvz, smul_zero]
    have hsm : ∀ (c : ℝ) z, S0 (c • z) = c ^ 2 * S0 z := fun c z => by
      simp only [hS0, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rcases U.eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun z hvz => ?_⟩
      by_cases hz : z = 0
      · rw [hz]; simp [hS0]
      · exact absurd (hsc z hz hvz) (by rw [h0]; exact Set.notMem_empty _)
    · obtain ⟨z₀, hz₀, hmin⟩ := hUc.exists_isMinOn h0 hcts.continuousOn
      have hz₀' : z₀ ≠ 0 := by rintro rfl; have := hz₀.1; simp at this
      refine ⟨S0 z₀, hpos z₀ hz₀' hz₀.2, fun z hvz => ?_⟩
      by_cases hz : z = 0
      · rw [hz]; simp [hS0]
      · have h1 := hmin (hsc z hz hvz)
        have h2 : S0 z₀ ≤ S0 (‖z‖⁻¹ • z) := h1
        have h3 : 0 < ‖z‖ := norm_pos_iff.2 hz
        rw [hsm, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h2
        exact h2
  -- Taylor bounds
  set g : ℝ → ℝ := fun τ => v ⬝ᵥ (G τ *ᵥ v) with hgd
  have hg2 : ContDiffAt ℝ 2 g τ₀ := by
    simp only [hgd, dotProduct, mulVec]
    exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (ContDiffAt.sum fun j _ => (hG i j).mul contDiffAt_const)
  obtain ⟨c1, hc1, t1⟩ := taylor2 hg2
  choose c hc tc using fun p : Fin 3 × Fin 3 => taylor1 (hG p.1 p.2)
  set c2 := ∑ p, c p with hc2
  have hc20 : 0 ≤ c2 := Finset.sum_nonneg fun p _ => hc p
  have t2 : ∀ᶠ τ in 𝓝 τ₀, ∀ i j, |(G τ - G τ₀) i j| ≤ c2 * |τ - τ₀| := by
    have : ∀ᶠ τ in 𝓝 τ₀, ∀ p : Fin 3 × Fin 3, |G τ p.1 p.2 - G τ₀ p.1 p.2| ≤ c p * |τ - τ₀| := Filter.eventually_all.2 tc
    filter_upwards [this] with τ h i j
    rw [Matrix.sub_apply]
    exact (h (i, j)).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun p _ => hc p) (Finset.mem_univ (i, j))) (abs_nonneg _))
  -- the coefficients
  set μ := deriv g τ₀ / (2 * V) with hμ
  set X := 3 * ‖x₀‖ with hX
  have hX0 : 0 ≤ X := by positivity
  have hXz : ∀ z, |x₀ ⬝ᵥ z| ≤ X * ‖z‖ := fun z => by
    rw [dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin 3)), |x₀ i * z i| ≤ ‖x₀‖ * ‖z‖ := fun i _ => by
      rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm x₀ i) (norm_le_pi_norm z i) (abs_nonneg _) (norm_nonneg _)
    refine (Finset.sum_le_sum this).trans ?_
    simp [hX]; linarith
  set c3 := c1 + V ^ 2 * (|μ| + 1) ^ 2 / g₀ with hc3
  set c4 := 9 * c2 * ‖v‖ + (|μ| + 1) * V / g₀ * X with hc4
  have hc30 : 0 ≤ c3 := by positivity
  have hc40 : 0 ≤ c4 := by positivity
  set ν := (c3 + 2 * c4 ^ 2 / l) / (2 * V) with hν
  have hν0 : 0 ≤ ν := by positivity
  refine ⟨-μ • v, ν • v, ?_⟩
  have t3 : ∀ᶠ τ in 𝓝 τ₀, |τ - τ₀| * (ν + 1) ≤ 1 ∧ 9 * (c2 * |τ - τ₀|) ≤ l / 2 := by
    have f1 : Tendsto (fun τ : ℝ => |τ - τ₀| * (ν + 1)) (𝓝 τ₀) (𝓝 0) := by
      have : Continuous fun τ : ℝ => |τ - τ₀| * (ν + 1) := by fun_prop
      simpa using this.tendsto τ₀
    have f2 : Tendsto (fun τ : ℝ => 9 * (c2 * |τ - τ₀|)) (𝓝 τ₀) (𝓝 0) := by
      have : Continuous fun τ : ℝ => 9 * (c2 * |τ - τ₀|) := by fun_prop
      simpa using this.tendsto τ₀
    exact (f1.eventually (ge_mem_nhds one_pos)).and (f2.eventually (ge_mem_nhds (by positivity)))
  filter_upwards [t1, t2, t3] with τ h1 h2 ⟨h3, h4⟩
  set d := τ - τ₀ with hd
  refine blk_psd hg (hs τ) fun y => ?_
  -- decompose `y = α v + z`
  set α := (v ⬝ᵥ y) / V with hα
  set z := y - α • v with hz
  have hvz : v ⬝ᵥ z = 0 := by rw [hz, dotProduct_sub, dotProduct_smul, smul_eq_mul, hα, ← hV]; field_simp; ring
  have hy : y = α • v + z := by rw [hz]; abel
  clear_value z
  set x := x₀ + d • (-μ • v) + d ^ 2 • (ν • v) with hx
  set e := -d * μ + d ^ 2 * ν with he
  have hxv : x ⬝ᵥ v = -g₀ + e * V := by
    simp only [hx, add_dotProduct, smul_dotProduct, smul_eq_mul, ← hV, he]
    linear_combination hv1
  have hxz : x ⬝ᵥ z = x₀ ⬝ᵥ z := by
    simp only [hx, add_dotProduct, smul_dotProduct, smul_eq_mul, hvz]; ring
  have he1 : |e| ≤ |d| * (|μ| + 1) := by
    have e1 : e = d * (-μ + d * ν) := by rw [he]; ring
    rw [e1, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    rw [abs_neg, abs_mul, abs_of_nonneg hν0]
    have := abs_nonneg d
    linarith
  -- the three parts of the form
  have p1 : (2 * ν * V - c3) * d ^ 2 ≤ v ⬝ᵥ (G τ *ᵥ v) - (x ⬝ᵥ v) ^ 2 / g₀ := by
    have a1 : g τ₀ = g₀ := by
      have : G τ₀ *ᵥ v = -x₀ := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hv2
      simp only [hgd, this, dotProduct_neg, dotProduct_comm v x₀]; linarith
    have a2 : deriv g τ₀ = 2 * V * μ := by rw [hμ]; field_simp
    rw [a1, a2] at h1
    have a3 := (abs_le.1 h1).1
    have a4 : e ^ 2 ≤ d ^ 2 * (|μ| + 1) ^ 2 := by
      rw [← sq_abs e, ← sq_abs d, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) he1 2
    have a5 : e ^ 2 * V ^ 2 / g₀ ≤ d ^ 2 * (V ^ 2 * (|μ| + 1) ^ 2 / g₀) := by
      rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hg.le
      have := mul_le_mul_of_nonneg_right a4 (sq_nonneg V); linarith
    have a6 : (x ⬝ᵥ v) ^ 2 / g₀ = g₀ - 2 * e * V + e ^ 2 * V ^ 2 / g₀ := by rw [hxv]; field_simp; ring
    rw [a6, hc3]
    have a7 : g τ = v ⬝ᵥ (G τ *ᵥ v) := rfl
    rw [← a7]
    have a8 : 2 * e * V = -(d * (2 * V * μ)) + 2 * ν * V * d ^ 2 := by rw [he]; ring
    have a9 : (2 * ν * V - (c1 + V ^ 2 * (|μ| + 1) ^ 2 / g₀)) * d ^ 2 = 2 * ν * V * d ^ 2 - c1 * d ^ 2 - d ^ 2 * (V ^ 2 * (|μ| + 1) ^ 2 / g₀) := by ring
    rw [a9]
    linarith
  have p2 : |v ⬝ᵥ (G τ *ᵥ z) - (x ⬝ᵥ v) * (x ⬝ᵥ z) / g₀| ≤ c4 * |d| * ‖z‖ := by
    have a1 : v ⬝ᵥ (G τ₀ *ᵥ z) = -(x₀ ⬝ᵥ z) := by
      have h5 : G τ₀ *ᵥ v = -x₀ := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hv2
      have h6 : v ᵥ* G τ₀ = G τ₀ *ᵥ v := by conv_rhs => rw [← hs τ₀, mulVec_transpose]
      rw [dotProduct_mulVec, h6, h5, neg_dotProduct]
    have a2 : v ⬝ᵥ (G τ *ᵥ z) = -(x₀ ⬝ᵥ z) + v ⬝ᵥ ((G τ - G τ₀) *ᵥ z) := by rw [sub_mulVec, dotProduct_sub, a1]; ring
    have a3 : v ⬝ᵥ (G τ *ᵥ z) - (x ⬝ᵥ v) * (x ⬝ᵥ z) / g₀ = v ⬝ᵥ ((G τ - G τ₀) *ᵥ z) - e * V / g₀ * (x₀ ⬝ᵥ z) := by
      rw [a2, hxv, hxz]; field_simp; ring
    rw [a3]
    have a4 := form_le h2 v z
    have a5 : |e * V / g₀ * (x₀ ⬝ᵥ z)| ≤ |d| * (|μ| + 1) * V / g₀ * (X * ‖z‖) := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hV0, abs_of_pos hg]
      exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he1 hV0.le) hg.le) (hXz z) (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ((add_le_add a4 a5).trans (le_of_eq ?_))
    rw [hc4]; ring
  have p3 : l / 2 * ‖z‖ ^ 2 ≤ z ⬝ᵥ (G τ *ᵥ z) - (x ⬝ᵥ z) ^ 2 / g₀ := by
    have a1 := hS z hvz
    have a2 := form_le h2 z z
    have a3 : z ⬝ᵥ (G τ *ᵥ z) - (x ⬝ᵥ z) ^ 2 / g₀ = S0 z + z ⬝ᵥ ((G τ - G τ₀) *ᵥ z) := by
      rw [hxz, hS0, sub_mulVec, dotProduct_sub]; ring
    rw [a3]
    have a4 := (abs_le.1 a2).1
    have a5 : 9 * (c2 * |d|) * (‖z‖ * ‖z‖) ≤ l / 2 * (‖z‖ * ‖z‖) := mul_le_mul_of_nonneg_right h4 (mul_self_nonneg _)
    rw [sq] at a1 ⊢
    linarith
  -- combine
  have hexp := expand (hs τ) x v z α g₀
  rw [← hy] at hexp
  have hν2 : 2 * ν * V - c3 = 2 * c4 ^ 2 / l := by rw [hν]; field_simp; ring
  rw [hν2] at p1
  have q := combine (α := α) hl p1 p2 p3
  rw [← hexp] at q
  linarith
end Dodecagonal
