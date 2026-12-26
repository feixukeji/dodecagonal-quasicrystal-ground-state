import Dodecagonal.ModMean

/-! # The energy of the part near the star -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Rep OneStar
open scoped SchwartzMap InnerProductSpace ENNReal

namespace Dat
variable {M t₁ : ℝ}

lemma ur_pow (D : Dat.{u} M t₁) (n : ℕ) : ((∫ ω, D.ur ω ^ n ∂D.sys.P : ℝ) : ℂ) = (D.t : ℂ) ^ n * meanL D.sys.P ((∑ j, V M t₁ j D) ^ n) := by
  rw [← integral_complex_ofReal, ← smul_eq_mul, ← map_smul, ← smul_pow]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [ofReal_pow, ← ur_eq]; rfl

lemma m_int (D : Dat.{u} M t₁) : Integrable (fun ω => m2 (D.pt ω)) D.sys.P ∧ Integrable (fun ω => m3 (D.pt ω)) D.sys.P ∧ Integrable (fun ω => m4 (D.pt ω)) D.sys.P := by
  have h : ∀ f g : D.sys.Ω → ℂ, IsSm f → IsSm g → IsSm (fun ω => f ω * g ω) := fun f g hf hg => hf.mul hg
  have hj : ∀ j, IsSm fun ω => D.pt ω j := fun j => (V M t₁ j D).2
  refine ⟨integrable_finsetSum _ fun i _ => (h _ _ (hj _) (hj _)).integrable, ?_, ?_⟩
  · refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_
    split_ifs
    · exact (h _ _ (h _ _ (hj _) (hj _)) (hj _)).integrable
    · exact integrable_zero _ _ _
  · refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
    split_ifs
    · exact (h _ _ (h _ _ (h _ _ (hj _) (hj _)) (hj _)) (hj _)).integrable
    · exact integrable_zero _ _ _

attribute [local irreducible] m2 m3 m4

lemma pt_bdd (D : Dat.{u} M t₁) : ∃ C, ∀ ω j, ‖D.pt ω j‖ ≤ C := by
  choose C hC using fun j => V_bdd (M := M) (t₁ := t₁) j
  exact ⟨∑ j, |C j|, fun ω j => ((hC j D ω).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))⟩
lemma pt_meas (D : Dat.{u} M t₁) (j : Fin 24) : Measurable fun ω => D.pt ω j := (V M t₁ j D).2.meas

theorem energy_eq (D : Dat.{u} M t₁) : rOf D.t * ∫ ω, D.ur ω ^ 2 ∂D.sys.P - ∫ ω, D.ur ω ^ 3 ∂D.sys.P + ∫ ω, D.ur ω ^ 4 ∂D.sys.P
    = eOf D.t + D.t ^ 3 * ∫ ω, OneStar.Pt D.t (D.pt ω) ∂D.sys.P := by
  obtain ⟨i2, i3, i4⟩ := D.m_int
  have h1 : ((∫ ω, OneStar.Pt D.t (D.pt ω) ∂D.sys.P : ℝ)) = (((12 - 282 * D.t : ℝ) : ℂ) * (∫ ω, m2 (D.pt ω) ∂D.sys.P) - (∫ ω, m3 (D.pt ω) ∂D.sys.P)
      + (D.t : ℂ) * (∫ ω, m4 (D.pt ω) ∂D.sys.P) + ((3384 * D.t - 96 : ℝ) : ℂ)).re := by
    have k1 : Integrable (fun ω => ((12 - 282 * D.t : ℝ) : ℂ) * m2 (D.pt ω)) D.sys.P := i2.const_mul _
    have k2 : Integrable (fun ω => ((12 - 282 * D.t : ℝ) : ℂ) * m2 (D.pt ω) - m3 (D.pt ω)) D.sys.P := k1.sub i3
    have k3 : Integrable (fun ω => (D.t : ℂ) * m4 (D.pt ω)) D.sys.P := i4.const_mul _
    have k4 : Integrable (fun ω => ((12 - 282 * D.t : ℝ) : ℂ) * m2 (D.pt ω) - m3 (D.pt ω) + (D.t : ℂ) * m4 (D.pt ω)) D.sys.P := k2.add k3
    have k5 : Integrable (fun ω => ((12 - 282 * D.t : ℝ) : ℂ) * m2 (D.pt ω) - m3 (D.pt ω) + (D.t : ℂ) * m4 (D.pt ω) + ((3384 * D.t - 96 : ℝ) : ℂ)) D.sys.P := k4.add (integrable_const _)
    have e : ∫ ω, (((12 - 282 * D.t : ℝ) : ℂ) * m2 (D.pt ω) - m3 (D.pt ω) + (D.t : ℂ) * m4 (D.pt ω) + ((3384 * D.t - 96 : ℝ) : ℂ)) ∂D.sys.P
        = ((12 - 282 * D.t : ℝ) : ℂ) * (∫ ω, m2 (D.pt ω) ∂D.sys.P) - (∫ ω, m3 (D.pt ω) ∂D.sys.P)
      + (D.t : ℂ) * (∫ ω, m4 (D.pt ω) ∂D.sys.P) + ((3384 * D.t - 96 : ℝ) : ℂ) := by
      rw [integral_add k4 (integrable_const _), integral_add k2 k3, integral_sub k1 i3, integral_const_mul, integral_const_mul, integral_const]
      simp
    rw [← e]
    exact integral_re (𝕜 := ℂ) k5
  have e2 := (D.ur_pow 2).trans (congrArg (fun z => (D.t : ℂ) ^ 2 * z) D.mean2)
  have e3 := (D.ur_pow 3).trans (congrArg (fun z => (D.t : ℂ) ^ 3 * z) D.mean3)
  have e4 := (D.ur_pow 4).trans (congrArg (fun z => (D.t : ℂ) ^ 4 * z) D.mean4)
  have f2 := congrArg re e2
  have f3 := congrArg re e3
  have f4 := congrArg re e4
  rw [ofReal_re, ← ofReal_pow, re_ofReal_mul] at f2 f3 f4
  rw [h1, f2, f3, f4]
  simp only [add_re, sub_re, re_ofReal_mul, ofReal_re, rOf, eOf]
  ring

/-- the constant in the lower bound -/
noncomputable def c0 (t₁ : ℝ) : ℝ := (4 / 141) ^ 3 * (1 / 100 * (141 * t₁ - 4))
lemma c0_pos (D : Dat.{u} M t₁) : 0 < c0 t₁ := by
  have := D.h0; unfold c0; have h : 0 < 141 * t₁ - 4 := by linarith
  positivity

theorem energy_ge (D : Dat.{u} M t₁) : eOf D.t + c0 t₁ * D.ED ≤ rOf D.t * ∫ ω, D.ur ω ^ 2 ∂D.sys.P - ∫ ω, D.ur ω ^ 3 ∂D.sys.P + ∫ ω, D.ur ω ^ 4 ∂D.sys.P := by
  rw [energy_eq]
  have ht := D.t_pos
  have ht1 := D.ht
  have h0 := D.h0
  obtain ⟨i2, i3, i4⟩ := D.m_int
  have hi : Integrable (fun ω => OneStar.Pt D.t (D.pt ω)) D.sys.P := by
    have h3 := (((i2.const_mul ((12 - 282 * D.t : ℝ) : ℂ)).sub i3).add (i4.const_mul (D.t : ℂ))).add (integrable_const ((3384 * D.t - 96 : ℝ) : ℂ))
    exact h3.re
  have h1 : (1 / 100 * (141 * D.t - 4)) * D.ED ≤ ∫ ω, OneStar.Pt D.t (D.pt ω) ∂D.sys.P := by
    rw [ED, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (by linarith) (diffSum_nonneg _ _)) hi (Eventually.of_forall fun ω => ?_)
    refine le_trans ?_ (Pt_bound (a := D.pt ω) (fun i => D.pt_neg ω i) ht.le D.ht')
    have := diffSum_nonneg (D.pt ω) diffs4
    have h5 : 0 ≤ 5 - 141 * D.t := by linarith [D.ht']
    simp only; nlinarith [mul_nonneg h5 this]
  have h2 : c0 t₁ * D.ED ≤ D.t ^ 3 * ((1 / 100 * (141 * D.t - 4)) * D.ED) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ D.ED_nonneg
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) ht.le 3) (by linarith) (by linarith) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg D.t_pos'.le 3)
  linarith
end Dat
end Dodecagonal
