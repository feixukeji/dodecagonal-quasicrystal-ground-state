import Dodecagonal.Paper81Lim2

/-! # Theorem 8.1 -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap ENNReal InnerProductSpace
open Rep

namespace P81

/-! ### the choice of `x^ρ` -/
/-- `g₀ > 0` if `x₀ ≠ 0` -/
lemma g0_pos {g₀ : ℝ} {x₀ : Fin 3 → ℝ} {G : Matrix (Fin 3) (Fin 3) ℝ} (h : (blk g₀ x₀ G).PosSemidef) {i : Fin 3} (hi : x₀ i ≠ 0) : 0 < g₀ := by
  by_contra h0
  push Not at h0
  set s : ℝ := -(G i i + 1) / (2 * x₀ i)
  have h1 := h.dotProduct_mulVec_nonneg (Sum.elim (fun _ => s) (Pi.single i 1))
  rw [blk_mulVec] at h1
  have h2 : (s * g₀ + x₀ i) * s + (s * x₀ i + G i i) = g₀ * s ^ 2 + 2 * x₀ i * s + G i i := by ring
  have h3 : 2 * x₀ i * s = -(G i i + 1) := by simp only [s]; field_simp
  have h4 : star (Sum.elim (fun _ : Unit => s) (Pi.single i 1 : Fin 3 → ℝ)) ⬝ᵥ Sum.elim (fun _ => g₀ * s + x₀ ⬝ᵥ Pi.single i 1) (s • x₀ + G.mulVec (Pi.single i 1)) = g₀ * s ^ 2 + 2 * x₀ i * s + G i i := by
    simp [dotProduct, Fintype.sum_sum_type, Pi.single_apply, Matrix.mulVec]; ring
  have h5 : 0 ≤ g₀ * s ^ 2 + 2 * x₀ i * s + G i i := by rw [← h4]; exact h1
  nlinarith [mul_nonneg (neg_nonneg.2 h0) (sq_nonneg s)]

lemma G_cd (D : Data) (i j : Fin 3) (τ₀ : ℝ) : ContDiffAt ℝ 2 (fun τ => D.G τ i j) τ₀ := by
  have h : ∃ F : Polynomial ℝ, (fun τ => D.G τ i j) = fun τ => F.eval τ := by
    fin_cases i <;> fin_cases j
    · exact ⟨D.g11, rfl⟩
    · exact ⟨D.hC, rfl⟩
    · exact ⟨D.hA, rfl⟩
    · exact ⟨D.hC, rfl⟩
    · exact ⟨D.gqq, rfl⟩
    · exact ⟨D.hB, rfl⟩
    · exact ⟨D.hA, rfl⟩
    · exact ⟨D.hB, rfl⟩
    · exact ⟨Polynomial.C (1 / 2) * (D.g1q + D.hD), funext fun τ => by simp [Data.G]⟩
  obtain ⟨F, e⟩ := h
  rw [e]; exact (Polynomial.contDiff_aeval (𝕜 := ℝ) F 2).contDiffAt

lemma quad_deg (a b c : ℝ) : (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2).natDegree ≤ 2 := by compute_degree
/-- the polynomials `x^ρ`, from Lemma 8.3 -/
lemma exists_x (D : Data) {τ₀ g₀ : ℝ} {x₀ v : Fin 3 → ℝ} (hg : 0 < g₀) (hp : (blk g₀ x₀ (D.G τ₀)).PosSemidef) (hk : LinearMap.ker (Matrix.toLin' (blk g₀ x₀ (D.G τ₀))) = Submodule.span ℝ {Sum.elim (fun _ => 1) v}) :
    ∃ X : Fin 3 → Polynomial ℝ, (∀ i, (X i).natDegree ≤ 2) ∧ (fun i => (X i).eval τ₀) = x₀ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ τ, |τ - τ₀| < ε → (blk g₀ (fun i => (X i).eval τ) (D.G τ)).PosSemidef := by
  obtain ⟨x₁, x₂, h⟩ := lemma_8_3 (fun i j => G_cd D i j τ₀) (fun τ => Matrix.ext fun i j => G_symm' τ j i) hg hp hk
  obtain ⟨ε, hε, h'⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨fun i => Polynomial.C (x₀ i - τ₀ * x₁ i + τ₀ ^ 2 * x₂ i) + Polynomial.C (x₁ i - 2 * τ₀ * x₂ i) * Polynomial.X + Polynomial.C (x₂ i) * Polynomial.X ^ 2, fun i => quad_deg _ _ _, funext fun i => by simp; ring, ε, hε, fun τ hτ => ?_⟩
  have h1 := h' (show dist τ τ₀ < ε by rw [Real.dist_eq]; exact hτ)
  have e : (fun i => (Polynomial.C (x₀ i - τ₀ * x₁ i + τ₀ ^ 2 * x₂ i) + Polynomial.C (x₁ i - 2 * τ₀ * x₂ i) * Polynomial.X + Polynomial.C (x₂ i) * Polynomial.X ^ 2).eval τ) = x₀ + (τ - τ₀) • x₁ + (τ - τ₀) ^ 2 • x₂ := by
    funext i; simp; ring
  rw [e]; exact h1

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {ψ a b : Lp ℂ 4 P} {η : ℝ}

/-- the components are averages of the field -/
theorem NearShell.eq (n : NearShell P η ψ a b) (hη : η ≤ 1 / 1000000) : a = pA P ψ ∧ b = pB P ψ := by
  obtain ⟨q1, q2, q3, q4⟩ := q_num
  have h5 : η ≤ 1 / 100000 := by linarith
  have ka : ∀ k ∈ Ash 1 η, |‖k‖ ^ 2 - 1| ≤ 1 / 200000 := fun k hk => by
    have := (Ash_sq hk h5 (by norm_num) (by norm_num)).1; rw [one_pow] at this; linarith
  have kb : ∀ k ∈ Ash q η, |‖k‖ ^ 2 - rr| ≤ 1 / 200000 := fun k hk => by
    have := (Ash_sq hk h5 (by linarith) (by linarith)).1; rw [q2r] at this; linarith
  have r := rr_bds
  have e : incl P ψ = incl P a + incl P b := by rw [n.sum, map_add]
  have m1 : ∀ k ∈ Ash 1 η, zet1.f k = 1 := fun k hk => rcut_one (ka k hk)
  have m2 : ∀ k ∈ Ash q η, zet1.f k = 0 := fun k hk => rcut_zero (by
    have := abs_le.1 (kb k hk)
    exact le_trans (by linarith) (le_abs_self _))
  have m3 : ∀ k ∈ Ash 1 η, zetr.f k = 0 := fun k hk => rcut_zero (by
    have := abs_le.1 (ka k hk)
    exact le_trans (by linarith) (neg_le_abs _))
  have m4 : ∀ k ∈ Ash q η, zetr.f k = 1 := fun k hk => rcut_one (kb k hk)
  constructor
  · refine incl_injective ?_
    rw [pA, incl_oP, e, (R2 P).op_add zet1.kr.integrable, cut_keep n.ca m1, cut_kill n.cb m2, add_zero]
  · refine incl_injective ?_
    rw [pB, incl_oP, e, (R2 P).op_add zetr.kr.integrable, cut_kill n.ca m3, cut_keep n.cb m4, zero_add]

lemma incl_one : incl P (one4 P) = cl P 1 := Lp.ext (((incl_coe _).trans one4_coe).trans (cl_coe (1 : smAlg Ω)).symm)
lemma mean_sq {C : Lp ℂ 4 P} (hC : star C = C) : ⟪cl P 1, mul4 P C C⟫_ℂ = ((‖incl P C‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (⟪incl P C, incl P C⟫_ℂ) = ((‖incl P C‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [← h1, inner2, inner2]
  refine integral_congr_ae ?_
  have h2 := star_coe C
  rw [hC] at h2
  filter_upwards [cl_coe (P := P) 1, mul4_coe C C, incl_coe C, h2] with ω e1 e2 e3 e4
  rw [e1, e2, e3, ← e4]
  change (starRingEnd ℂ) 1 * _ = _
  rw [map_one, one_mul]

lemma star_lim {F : ℕ → Lp ℂ 4 P} {C : Lp ℂ 4 P} {f : ℕ → smAlg Ω} (h : Tendsto F atTop (𝓝 C)) (hl : ∀ n, LS (F n) (f n)) (hr : ∀ n, cj (f n) = f n) : star C = C := by
  have e : ∀ n, star (F n) = F n := fun n => Lp.ext (by
    filter_upwards [star_coe (F n), (hl n).ae] with ω e1 e2
    rw [e1, e2]; exact congrFun (congrArg Subtype.val (hr n)) ω)
  refine tendsto_nhds_unique (f := F) (l := atTop) ?_ h
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine h.congr fun n => ?_
  have h1 : star (F n - C) = star (F n) - star C := Lp.ext (by
    filter_upwards [star_coe (F n - C), Lp.coeFn_sub (F n) C, Lp.coeFn_sub (star (F n)) (star C), star_coe (F n), star_coe C] with ω e1 e2 e3 e4 e5
    rw [e1, e2, e3, Pi.sub_apply, Pi.sub_apply, map_sub, e4, e5])
  rw [← norm_star4 (F n - C), h1, e]

/-- the vectors of a near-shell field satisfy the conditions of the abstract inequality -/
theorem vec_of {g : ℕ → Lp ℂ 4 P} {x y : ℕ → smAlg Ω} (S : Seq ψ g x y) (ca : (R2 P).Con (incl P (pA P ψ)) (Ash 1 η)) (cb : (R2 P).Con (incl P (pB P ψ)) (Ash q η)) :
    Vec (R2 P) η (incl P (pA P ψ)) (incl P (pB P ψ)) (BB P (pA P ψ) (pB P ψ)) (JJ P (pA P ψ) (pB P ψ)) (cl P 1) := by
  obtain ⟨q1, q2, q3, q4⟩ := q_num
  have r := q2r
  have h1 : Tendsto (fun n => pA P (g n)) atTop (𝓝 (pA P ψ)) := oP_tendsto _ S.lim
  have h2 : Tendsto (fun n => pB P (g n)) atTop (𝓝 (pB P ψ)) := oP_tendsto _ S.lim
  have s2 : Ss ⊆ Scp 2 := fun k hk => by
    have a1 := hk.1
    have a2 := hk.2
    constructor
    · show (q - 1) ^ 2 - 0.001 ≤ ‖k‖ ^ 2; nlinarith
    · show ‖k‖ ^ 2 ≤ (q + 1) ^ 2 + 0.001; nlinarith
  have r1 : star (pA P ψ) = pA P ψ := star_lim h1 S.la fun n => (S.n2 n).ra
  have r2 : star (pB P ψ) = pB P ψ := star_lim h2 S.lb fun n => (S.n2 n).rb
  refine ⟨ca, cb, fun i => ?_, ?_, con_one, ?_, mean_sq r1, mean_sq r2⟩
  · refine con_lim (mScp i) (bb_tendsto h1 h2 i) fun n => ?_
    have : BB P (pA P (g n)) (pB P (g n)) = VB P (x n) (y n) := (S.la n).bb (S.lb n)
    rw [this]
    fin_cases i
    · exact (con_aa (S.n2 n).pa (S.n2 n).pa).mono fun k (hk : ‖k‖ ^ 2 ≤ 4001 / 1000) => show ‖k‖ ^ 2 ≤ 4.001 by linarith
    · exact (con_bb (S.n2 n).pb (S.n2 n).pb).mono fun k (hk : ‖k‖ ^ 2 ≤ 14929 / 1000) => show ‖k‖ ^ 2 ≤ 4 * q ^ 2 + 0.001 by have := rr_bds.1; rw [r]; linarith
    · exact ((con_ab (S.n2 n).pa (S.n2 n).pb).mono s2).smul (mScp 2) _
  · have hJ : Tendsto (fun n => JJ P (pA P (g n)) (pB P (g n))) atTop (𝓝 (JJ P (pA P ψ) (pB P ψ))) := (mul4_tendsto (D_tendsto _ _ S.lim) (D_tendsto _ _ S.lim)).sub (mul4_tendsto (D_tendsto _ _ S.lim) (D_tendsto _ _ S.lim))
    refine con_lim (mScp 2) hJ fun n => ?_
    have : JJ P (pA P (g n)) (pB P (g n)) = VJ P (x n) (y n) := (S.la n).jj (S.lb n)
    rw [this]
    exact ((con_act mSs (fun f g => con_ab) (S.n2 n).pa (S.n2 n).pb _).mono s2).smul (mScp 2) _
  · have h3 : ‖cl P (1 : smAlg Ω)‖ ^ 2 = 1 := by
      have := tr_inner (P := P) (1 : smAlg Ω)
      rw [tr_one] at this
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (cl P (1 : smAlg Ω))).symm.trans (congrArg Complex.re this).symm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3

/-- **`‖ρ(D)ψ‖`**, `‖ρ(D)ψ‖² = ∑_ρ 𝔼|(-Δ-ρ²)ψ_ρ|²` -/
noncomputable def rhoD (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : Lp ℂ 4 P) : ℝ := √(‖incl P (Shl P 1 a)‖ ^ 2 + ‖incl P (Shl P q b)‖ ^ 2)
end

/-- **Theorem 8.1.** Let `t ∈ [4/141, 22/705]`, let `Dt t` be the affine interpolation of the two certificates (it satisfies (I1)-(I4), (P1)-(P4) by `cond_t`)
and let `χ₀` be a cut-off function. There are quadratic polynomials `x^ρ` with the prescribed values, `η > 0` and `K` such that for all real near-shell fields `ψ = ψ₁ + ψ_q ∈ L⁴`
(a) `Σ_t[ψ] ≥ 0`; (b) `|P_t(ψ) - Σ_t[ψ]| ≤ K ‖ρ(D)ψ‖ (‖ψ‖₆³ + ‖ψ‖₄²)`; (c) if `ρ(D)ψ = 0`, then `P_t(ψ) = Σ_t[ψ] ≥ 0`. -/
theorem main {t : ℝ} (ht1 : 4 / 141 ≤ t) (ht2 : t ≤ 22 / 705) {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) :
    ∃ (X1 Xq : Fin 3 → Polynomial ℝ) (η K : ℝ), (∀ i, (X1 i).natDegree ≤ 2) ∧ (∀ i, (Xq i).natDegree ≤ 2) ∧ (fun i => (X1 i).eval 1) = (Dt t).x1 ∧ (fun i => (Xq i).eval (q ^ 2)) = (Dt t).xq ∧ 0 < η ∧ 0 ≤ K ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (ψ a b : Lp ℂ 4 P), NearShell P η ψ a b →
        0 ≤ Sigma P (Dt t) t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) a b
        ∧ (eLpNorm (ψ : Ω → ℂ) 6 P ≠ ∞ → |PtF P t ψ - Sigma P (Dt t) t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) a b| ≤ K * rhoD P a b * ((eLpNorm (ψ : Ω → ℂ) 6 P).toReal ^ 3 + (eLpNorm (ψ : Ω → ℂ) 4 P).toReal ^ 2))
        ∧ (rhoD P a b = 0 → PtF P t ψ = Sigma P (Dt t) t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) a b) := by
  obtain ⟨q1, q2, q3, q4⟩ := q_num
  have hc := cond_t ht1 ht2
  obtain ⟨p1, v1, k1⟩ := hc.P4
  obtain ⟨pq, vq, kq⟩ := hc.P4'
  have g1 : 0 < (Dt t).g₀1 t := g0_pos p1 (i := 0) (by change -(1 / 2 : ℝ) ≠ 0; norm_num)
  have gq : 0 < (Dt t).g₀q t := g0_pos pq (i := 1) (by change -(1 / 2 : ℝ) ≠ 0; norm_num)
  obtain ⟨X1, d1, x1, ε1, he1, E1⟩ := exists_x (Dt t) g1 p1 k1
  obtain ⟨Xq, dq, xq, εq, heq, Eq⟩ := exists_x (Dt t) gq pq kq
  obtain ⟨K1, hK1, F1⟩ := Sig_est.{u} ht1 ht2 hχ x1 (by rw [← q2r]; exact xq) (e₀ := 1 / 2) (e₁ := 1 / 6) (d₀ := 1 / 2) (d₁ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K2, hK2, F2⟩ := Sig_est.{u} ht1 ht2 hχ x1 (by rw [← q2r]; exact xq) (e₀ := 1 / 4) (e₁ := 1 / 4) (d₀ := 1 / 2) (d₁ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set η : ℝ := min (1 / 1000000) (min (ε1 / 10) (εq / 10)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 / 1000000 := min_le_left _ _
  have hη2 : η ≤ ε1 / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ εq / 10 := (min_le_right _ _).trans (min_le_right _ _)
  have hη5 : η ≤ 1 / 100000 := by linarith
  have ck := cK_nonneg
  refine ⟨X1, Xq, η, 2 * K1 * (cK ^ 3 + cK ^ 2), d1, dq, x1, xq, hη0, by positivity, fun Ω _ _ _ P _ _ ψ a b n => ?_⟩
  obtain ⟨ea, eb⟩ := n.eq hη1
  obtain ⟨g, x, y, S⟩ := exists_seq n.real
  have ls := S.sigma (Dt t) t hχ X1 Xq
  have lp := S.pt t
  rw [← ea, ← eb] at ls lp
  rw [← n.sum] at lp
  have ld := (lp.sub ls).abs
  have l2 := S.ed2
  have l4 := S.ed4
  rw [← ea, ← eb] at l2 l4
  refine ⟨?_, fun h6 => ?_, fun h0 => ?_⟩
  · have hv := vec_of (η := η) S (by rw [← ea]; exact n.ca) (by rw [← eb]; exact n.cb)
    rw [← ea, ← eb] at hv
    refine SigV_nonneg hc hχ hη0.le hη5 g1 gq (fun i => Lb.of_cont (X1 i).continuous) (fun i => Lb.of_cont (Xq i).continuous) (fun k hk => E1 _ ?_) (fun k hk => Eq _ ?_) hv _
    · have := (Ash_sq hk hη5 (by norm_num) (by norm_num)).1; rw [one_pow] at this; linarith
    · have := (Ash_sq hk hη5 (by linarith) (by linarith)).1; linarith
  · set N6 := (eLpNorm (ψ : Ω → ℂ) 6 P).toReal
    set N4 := (eLpNorm (ψ : Ω → ℂ) 4 P).toReal
    have n6 : 0 ≤ N6 := ENNReal.toReal_nonneg
    have n4 : 0 ≤ N4 := ENNReal.toReal_nonneg
    have h1 : ∀ m, |Pt P t (x m + y m) - SigS P (Dt t) t χ₀ X1 Xq (x m) (y m)| ≤ K1 * (Ed P (1 / 2) (x m) (y m) * ((cK * N6) ^ 3 + (cK * N4) ^ 2)) := fun m => by
      refine (F1 Ω P _ _ (S.n2 m)).trans (mul_le_mul_of_nonneg_left ?_ hK1)
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Es_nonneg _ _ _ _) (S.es6 h6 m) 3) (Ed_nonneg _ _ _ _)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Es_nonneg _ _ _ _) (S.es4 m) 2) (Ed_nonneg _ _ _ _))
    have h2 := le_of_tendsto_of_tendsto' ld ((l2.mul_const ((cK * N6) ^ 3 + (cK * N4) ^ 2)).const_mul K1) h1
    refine h2.trans ?_
    set u := ‖incl P (Shl P 1 a)‖
    set v := ‖incl P (Shl P q b)‖
    have hu : u ≤ rhoD P a b := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hv : v ≤ rhoD P a b := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have h3 : (cK * N6) ^ 3 + (cK * N4) ^ 2 ≤ (cK ^ 3 + cK ^ 2) * (N6 ^ 3 + N4 ^ 2) := by
      have a1 : 0 ≤ cK ^ 3 * N4 ^ 2 := by positivity
      have a2 : 0 ≤ cK ^ 2 * N6 ^ 3 := by positivity
      nlinarith
    have h4 : 0 ≤ (cK * N6) ^ 3 + (cK * N4) ^ 2 := by positivity
    have h5 : (u + v) * ((cK * N6) ^ 3 + (cK * N4) ^ 2) ≤ (2 * rhoD P a b) * ((cK ^ 3 + cK ^ 2) * (N6 ^ 3 + N4 ^ 2)) :=
      mul_le_mul (by linarith) h3 h4 (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    calc K1 * ((u + v) * ((cK * N6) ^ 3 + (cK * N4) ^ 2)) ≤ K1 * ((2 * rhoD P a b) * ((cK ^ 3 + cK ^ 2) * (N6 ^ 3 + N4 ^ 2))) := mul_le_mul_of_nonneg_left h5 hK1
      _ = _ := by ring
  · have h1 : ‖incl P (Shl P 1 a)‖ ^ 2 + ‖incl P (Shl P q b)‖ ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 h0
    have z1 : ‖incl P (Shl P 1 a)‖ = 0 := by nlinarith [sq_nonneg ‖incl P (Shl P 1 a)‖, sq_nonneg ‖incl P (Shl P q b)‖]
    have z2 : ‖incl P (Shl P q b)‖ = 0 := by nlinarith [sq_nonneg ‖incl P (Shl P 1 a)‖, sq_nonneg ‖incl P (Shl P q b)‖]
    have y1 : Shl P 1 a = 0 := incl_injective (by rw [norm_eq_zero.1 z1, map_zero])
    have y2 : Shl P q b = 0 := incl_injective (by rw [norm_eq_zero.1 z2, map_zero])
    rw [y1, y2, norm_zero, add_zero] at l4
    rw [z1, z2, add_zero] at l2
    set N4 := (eLpNorm (ψ : Ω → ℂ) 4 P).toReal
    have h1 : ∀ m, |Pt P t (x m + y m) - SigS P (Dt t) t χ₀ X1 Xq (x m) (y m)| ≤ K2 * (Ed P (1 / 4) (x m) (y m) * (cK * N4) ^ 3 + Ed P (1 / 2) (x m) (y m) * (cK * N4) ^ 2) := fun m => by
      refine (F2 Ω P _ _ (S.n2 m)).trans (mul_le_mul_of_nonneg_left ?_ hK2)
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Es_nonneg _ _ _ _) (S.es4 m) 3) (Ed_nonneg _ _ _ _)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Es_nonneg _ _ _ _) (S.es4 m) 2) (Ed_nonneg _ _ _ _))
    have h2 := le_of_tendsto_of_tendsto' ld (((l4.mul_const ((cK * N4) ^ 3)).add (l2.mul_const ((cK * N4) ^ 2))).const_mul K2) h1
    rw [zero_mul, zero_mul, add_zero, mul_zero] at h2
    linarith [abs_nonpos_iff.1 h2]
end P81
end Dodecagonal
