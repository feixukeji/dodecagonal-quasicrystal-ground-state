import Dodecagonal.Paper81Unif
import Dodecagonal.Fields
import Dodecagonal.Bernstein

/-! # Theorem 8.1 for real functions, and the lower bound on the circles without separating stars -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap ENNReal InnerProductSpace
open Rep P81

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

/-- `P_t(ψ) = t 𝔼ψ⁴ - 𝔼ψ³ + (12 - 282 t) 𝔼ψ² + 3384 t - 96` -/
noncomputable def PtR (P : Measure Ω) (t : ℝ) (f : Ω → ℝ) : ℝ := (12 - 282 * t) * ∫ ω, f ω ^ 2 ∂P - ∫ ω, f ω ^ 3 ∂P + t * ∫ ω, f ω ^ 4 ∂P + 3384 * t - 96

lemma P81.ptF_real (hf : MemLp f 4 P) (t : ℝ) : PtF P t (toL4 hf) = PtR P t f := by
  have h4 : ‖mul4 P (toL4 hf) (toL4 hf)‖ ^ 2 = ∫ ω, f ω ^ 4 ∂P := by
    have h1 : (⟪mul4 P (toL4 hf) (toL4 hf), mul4 P (toL4 hf) (toL4 hf)⟫_ℂ) = ((∫ ω, f ω ^ 4 ∂P : ℝ) : ℂ) := by
      rw [inner2, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [mul4_coe (toL4 hf) (toL4 hf), toL4_coe hf] with ω e1 e2
      rw [e1, e2, ← ofReal_mul, conj_ofReal, ← ofReal_mul]; congr 1; ring
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans ((congrArg Complex.re h1).trans (ofReal_re _))
  rw [PtF, PtR, h4, m2_eq, m3_eq]; ring

/-- components in `L²` are automatically in `L⁴` -/
theorem P81.NearShell.of_L2 {ψ : Lp ℂ 4 P} (hψ : star ψ = ψ) {η : ℝ} (hη : η ≤ 1 / 1000000) {u v : Lp ℂ 2 P} (h : incl P ψ = u + v) (hu : (R2 P).Con u (Ash 1 η)) (hv : (R2 P).Con v (Ash q η)) :
    ∃ a b, incl P a = u ∧ incl P b = v ∧ NearShell P η ψ a b := by
  obtain ⟨q1, q2, q3, q4⟩ := q_num
  have h5 : η ≤ 1 / 100000 := by linarith
  have ka : ∀ k ∈ Ash 1 η, |‖k‖ ^ 2 - 1| ≤ 1 / 200000 := fun k hk => by
    have := (Ash_sq hk h5 (by norm_num) (by norm_num)).1; rw [one_pow] at this; linarith
  have kb : ∀ k ∈ Ash q η, |‖k‖ ^ 2 - rr| ≤ 1 / 200000 := fun k hk => by
    have := (Ash_sq hk h5 (by linarith) (by linarith)).1; rw [q2r] at this; linarith
  have r := rr_bds
  have m1 : ∀ k ∈ Ash 1 η, zet1.f k = 1 := fun k hk => rcut_one (ka k hk)
  have m2 : ∀ k ∈ Ash q η, zet1.f k = 0 := fun k hk => rcut_zero (by
    have := abs_le.1 (kb k hk)
    exact le_trans (by linarith) (le_abs_self _))
  have m3 : ∀ k ∈ Ash 1 η, zetr.f k = 0 := fun k hk => rcut_zero (by
    have := abs_le.1 (ka k hk)
    exact le_trans (by linarith) (neg_le_abs _))
  have m4 : ∀ k ∈ Ash q η, zetr.f k = 1 := fun k hk => rcut_one (kb k hk)
  have ea : incl P (pA P ψ) = u := by rw [pA, incl_oP, h, (R2 P).op_add zet1.kr.integrable, cut_keep hu m1, cut_kill hv m2, add_zero]
  have eb : incl P (pB P ψ) = v := by rw [pB, incl_oP, h, (R2 P).op_add zetr.kr.integrable, cut_kill hu m3, cut_keep hv m4, zero_add]
  exact ⟨_, _, ea, eb, hψ, incl_injective (by rw [map_add, ea, eb, h]), by rw [ea]; exact hu, by rw [eb]; exact hv⟩

/-- fields with `Lψ = 0` are near-shell fields with `ρ(D)ψ = 0` -/
theorem P81.NearShell.of_sharp (hf : MemLp f 4 P) (hs : SharpField P f) {η : ℝ} (hη : 0 ≤ η) : ∃ a b, NearShell P η (toL4 hf) a b ∧ rhoD P a b = 0 := by
  obtain ⟨g, hg⟩ := exists_kfield (toL4_real hf) ((sharp_iff hf).1 hs)
  have key : ∀ i, (R2 P).Con (incl P (g i)) (Ash (rad i) η) := fun i => Eventually.mono (helm_spec (rad_pos i).le (helm_incl (hg.helm i))) fun k hk => show |‖k‖ - rad i| ≤ η by rw [hk, sub_self, abs_zero]; exact hη
  have z : ∀ i, Shl P (rad i) (g i) = 0 := fun i => by rw [Shl, (hg.helm i).eq]; push_cast; module
  have r1 : rad false = 1 := rfl
  have r2 : rad true = q := rfl
  refine ⟨g false, g true, ⟨toL4_real hf, ?_, by have := key false; rwa [r1] at this, by have := key true; rwa [r2] at this⟩, ?_⟩
  · rw [hg.sum, Fintype.sum_bool, add_comm]
  · have z1 := z false
    have z2 := z true
    rw [r1] at z1; rw [r2] at z2
    rw [rhoD, z1, z2, map_zero, norm_zero]; simp
end

/-- **Theorem 8.1.** Let `χ₀` be a smooth cut-off as in Section 8.1. There are a width `η > 0` and a constant `K` such that for every `t ∈ [4/141, 22/705]` there are polynomials `x^ρ`
of degree at most two with the values prescribed in Section 8.1, such that for every stationary probability space and every real near-shell field `ψ = ψ₁ + ψ_q ∈ L⁴`:
(a) `Σ_t[ψ] ≥ 0`;
(b) `|P_t(ψ) - Σ_t[ψ]| ≤ K ‖ρ(D)ψ‖ (‖ψ‖₆³ + ‖ψ‖₄²)`;
(c) if `ρ(D)ψ = 0`, then `P_t(ψ) = Σ_t[ψ] ≥ 0`.
The data `Dt t` are the affine interpolation of the certificates of the paper at the two endpoints; they satisfy the conditions (I1)-(I4), (P1)-(P4). -/
theorem theorem_8_1 {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) : ∃ η K : ℝ, 0 < η ∧ η ≤ 1 / 1000000 ∧ 0 ≤ K ∧ ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 →
    (Dt t).Cond t ∧ ∃ X1 Xq : Fin 3 → Polynomial ℝ, (∀ i, (X1 i).natDegree ≤ 2) ∧ (∀ i, (Xq i).natDegree ≤ 2)
      ∧ (fun i => (X1 i).eval 1) = (Dt t).x1 ∧ (fun i => (Xq i).eval (q ^ 2)) = (Dt t).xq ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (f : Ω → ℝ) (hf : MemLp f 4 P) (a b : Lp ℂ 4 P), NearShell P η (toL4 hf) a b →
        0 ≤ Sigma P (Dt t) t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) a b
        ∧ (MemLp f 6 P → |PtR P t f - Sigma P (Dt t) t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) a b| ≤ K * rhoD P a b * ((eLpNorm f 6 P).toReal ^ 3 + (eLpNorm f 4 P).toReal ^ 2))
        ∧ (rhoD P a b = 0 → PtR P t f = Sigma P (Dt t) t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) a b ∧ 0 ≤ PtR P t f) := by
  obtain ⟨η, K, hη, hη', hK, H⟩ := P81.main_unif.{u} hχ
  refine ⟨η, K, hη, hη', hK, fun t ht1 ht2 => ?_⟩
  obtain ⟨X1, Xq, d1, dq, x1, xq, h⟩ := H t ht1 ht2
  refine ⟨cond_t ht1 ht2, X1, Xq, d1, dq, x1, xq, fun Ω _ _ _ P _ _ f hf a b n => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h Ω P _ a b n
  have e : ∀ p, eLpNorm (toL4 hf : Ω → ℂ) p P = eLpNorm f p P := fun p => by
    rw [eLpNorm_congr_ae (toL4_coe hf)]
    exact eLpNorm_congr_norm_ae (memLp_ofReal hf).aestronglyMeasurable hf.aestronglyMeasurable (Eventually.of_forall fun ω => Complex.norm_real _)
  rw [ptF_real, e, e] at h2
  rw [ptF_real] at h3
  exact ⟨h1, fun h6 => h2 h6.eLpNorm_ne_top, fun h0 => ⟨h3 h0, (h3 h0) ▸ h1⟩⟩

/-- cut-off functions exist -/
lemma P81.exists_chi : ∃ χ₀, Chi χ₀ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 40, 1 / 20, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, fun τ _ => b.nonneg, fun τ _ => b.le_one, fun τ h0 h1 => b.one_of_mem_closedBall ?_, fun τ h => b.zero_of_le_dist ?_⟩
  · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  · rw [dist_zero_right, Real.norm_eq_abs]; exact h.trans (le_abs_self _)

section
variable {Ω : Type u} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}
/-- **Theorem 8.1 (c)** for all fields with `Lψ = 0` -/
theorem theorem_8_1_c {t : ℝ} (ht1 : 4 / 141 ≤ t) (ht2 : t ≤ 22 / 705) (hf : MemLp f 4 P) (hs : SharpField P f) : 0 ≤ PtR P t f := by
  obtain ⟨χ₀, hχ⟩ := P81.exists_chi
  obtain ⟨η, K, hη, -, -, H⟩ := theorem_8_1.{u} hχ
  obtain ⟨-, X1, Xq, -, -, -, -, h⟩ := H t ht1 ht2
  obtain ⟨a, b, n, h0⟩ := NearShell.of_sharp hf hs hη.le
  exact ((h Ω P f hf a b n).2.2 h0).2

/-- **the consequence stated after Theorem 8.1**: `E_r(φ) ≥ e(r)` for all fields with `Lφ = 0` and `r = 12t - 282t²`, `t ∈ [4/141, 22/705]`, i.e. `r ∈ [352/3525, 16/141]`;
the proof does not separate the stars (no Lemma 3.1, no Theorem 4.1) -/
theorem theorem_8_1_lower {t : ℝ} (ht1 : 4 / 141 ≤ t) (ht2 : t ≤ 22 / 705) (hf : MemLp f 4 P) (hs : SharpField P f) : eOf t ≤ energyF P (rOf t) f := by
  have t0 : 0 < t := by linarith
  have hs' : SharpField P fun ω => t⁻¹ * f ω := by
    obtain ⟨μ, h1, h2⟩ := hs
    have := h1.finite
    refine ⟨ENNReal.ofReal (t⁻¹ ^ 2) • μ, ⟨μ.smul_finite ENNReal.ofReal_ne_top, fun x => ?_⟩, Measure.ae_smul_measure h2 _⟩
    have h3 : ∫ ω, t⁻¹ * f ω * (t⁻¹ * f (x +ᵥ ω)) ∂P = t⁻¹ ^ 2 * ∫ ω, f ω * f (x +ᵥ ω) ∂P := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
    rw [h3, ofReal_mul, ← h1.corr x, charFun_apply, charFun_apply, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    exact Complex.real_smul
  have h := theorem_8_1_c ht1 ht2 (hf.const_mul t⁻¹) hs'
  have s : ∀ n : ℕ, ∫ ω, (t⁻¹ * f ω) ^ n ∂P = t⁻¹ ^ n * ∫ ω, f ω ^ n ∂P := fun n => by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω => mul_pow _ _ _)
  rw [PtR, s, s, s] at h
  have h2 := mul_nonneg (pow_pos t0 3).le h
  have h3 : t ^ 3 * ((12 - 282 * t) * (t⁻¹ ^ 2 * ∫ ω, f ω ^ 2 ∂P) - t⁻¹ ^ 3 * ∫ ω, f ω ^ 3 ∂P + t * (t⁻¹ ^ 4 * ∫ ω, f ω ^ 4 ∂P) + 3384 * t - 96) = energyF P (rOf t) f - eOf t := by
    rw [energyF_eq hf, rOf, eOf]; field_simp; ring
  rw [h3] at h2; linarith
end
end Dodecagonal
