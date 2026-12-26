import Dodecagonal.ModSplit

/-! # The lower bound in Theorem 9.5 -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Rep OneStar Set
open scoped SchwartzMap InnerProductSpace ENNReal

namespace Dat
variable {M t₁ : ℝ}

lemma spec_univ (D : Dat.{u} M t₁) (f : smAlg D.sys.Ω) : ((R2 D.sys.P).spec (cl D.sys.P f)).real univ = n2 D.sys.P f ^ 2 := by
  have h2 := (R2 D.sys.P).norm_sp_sq (f := cl D.sys.P f) (m := fun _ => 1) (memLp_const 1)
  rw [(R2 D.sys.P).sp_one] at h2
  rw [n2_cl, h2]; simp
lemma spec_shell (D : Dat.{u} M t₁) (f : smAlg D.sys.Ω) (ρ : ℝ) : Integrable (fun k => (‖k‖ ^ 2 - ρ) ^ 2) ((R2 D.sys.P).spec (cl D.sys.P f)) ∧
    ∫ k, (‖k‖ ^ 2 - ρ) ^ 2 ∂((R2 D.sys.P).spec (cl D.sys.P f)) = n2 D.sys.P (shellOp D.sys.P ρ f) ^ 2 := by
  have h := nsq_op (P := D.sys.P) (g := cl D.sys.P f) (m := fun _ => 1) (memLp_const 1) (a := f) ((R2 D.sys.P).sp_one).symm (Polynomial.X - Polynomial.C ρ)
  simp only [norm_one, one_pow, one_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  exact ⟨h.1, by rw [n2_cl, shell_op, h.2]⟩

/-- the second order energy of the frequency `s`; frequencies on the circles do not contribute -/
noncomputable def bs (t : ℝ) (s : IV) : ℝ := by
  classical exact if ∃ i, s = Dvec i then 0 else gco t s ^ 2 / (4 * Wsym (toC s))
lemma bs_sum (t : ℝ) : ∑ s ∈ TF, bs t s ≤ e1 t := by
  classical
  rw [← e1_eq, ← Finset.sum_image (f := fun s => gco t s ^ 2 / (4 * Wsym (toC s))) (g := ofr) (s := Finset.univ) fun _ _ _ _ h => ofr_inj h]
  have h1 : ∑ s ∈ TF, bs t s = ∑ s ∈ TF.filter fun s => ¬∃ i, s = Dvec i, gco t s ^ 2 / (4 * Wsym (toC s)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : ∃ i, s = Dvec i
    · rw [bs, if_pos h, if_neg (not_not.2 h)]
    · rw [bs, if_neg h, if_pos h]
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Wsym_nonneg _))
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hs
  rcases TF_sub h2 with h | ⟨o, h⟩
  · exact absurd h h3
  · exact Finset.mem_image.2 ⟨o, Finset.mem_univ _, h.symm⟩

lemma term_bound {s : IV} (hs : s ∈ TF) : ∃ K, 0 ≤ K ∧ ∀ (D : Dat.{u} M t₁) (C : ℝ), 10 ^ 7 ≤ C →
    1 / 4 * ∫ k, iA C k ∂((R2 D.sys.P).spec (cl D.sys.P (D.Gs s))) ≤ bs D.t s / C + K * (√D.X + D.X) / C + K / C ^ 2 := by
  obtain ⟨K2, k2, h2⟩ := Gs_wave (M := M) (t₁ := t₁) s
  by_cases h : ∃ i, s = Dvec i
  · have hv : ‖toC s‖ = 1 ∨ ‖toC s‖ = q := by obtain ⟨i, rfl⟩ := h; exact Dc_mem_K i
    refine ⟨10 ^ 11 * K2, by positivity, fun D C hC => ?_⟩
    have hC0 : 0 < C := by linarith
    obtain ⟨i1, i2⟩ := D.spec_shell (D.Gs s) (‖toC s‖ ^ 2)
    have h3 := iA_on hC hv i1
    rw [i2] at h3
    have h4 : 10 ^ 11 / C * n2 D.sys.P (shellOp D.sys.P (‖toC s‖ ^ 2) (D.Gs s)) ^ 2 ≤ 10 ^ 11 / C * (K2 * D.X) := mul_le_mul_of_nonneg_left (h2 D) (by positivity)
    have h5 : bs D.t s = 0 := by rw [bs, if_pos h]
    have x0 := D.X_nonneg
    have x1 := Real.sqrt_nonneg D.X
    have e : 10 ^ 11 / C * (K2 * D.X) = 10 ^ 11 * K2 * D.X / C := by ring
    have h6 : 10 ^ 11 * K2 * D.X / C ≤ 10 ^ 11 * K2 * (√D.X + D.X) / C := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hC0.le
    have h7 : 0 ≤ 10 ^ 11 * K2 / C ^ 2 := by positivity
    have h8 : 0 ≤ 10 ^ 11 * K2 * D.X / C := by positivity
    rw [h5, zero_div]; linarith
  · obtain ⟨K1, k1, h1⟩ := Gs_sq (M := M) (t₁ := t₁) s
    obtain ⟨B, b0, hB⟩ := Gs_bdd (M := M) (t₁ := t₁) s
    have hW : 0 < Wsym (toC s) := by
      rcases TF_sub hs with h' | ⟨o, rfl⟩
      · exact absurd h' h
      · exact Wsym_ofr_pos o
    set W := Wsym (toC s)
    refine ⟨K1 / W + 10 ^ 14 / W * (B * √K2) + 10 ^ 14 * B ^ 2, by positivity, fun D C hC => ?_⟩
    have hC0 : 0 < C := by linarith
    obtain ⟨i1, i2⟩ := D.spec_shell (D.Gs s) (‖toC s‖ ^ 2)
    have h3 := iA_off hC ((TF_le hs).trans (by norm_num)) hW i1
    rw [i2, D.spec_univ, Real.sqrt_sq (n2_nonneg _ _), Real.sqrt_sq (n2_nonneg _ _)] at h3
    have x0 := D.X_nonneg
    have x1 := Real.sqrt_nonneg D.X
    have h5 : bs D.t s = gco D.t s ^ 2 / (4 * W) := by rw [bs, if_neg h]
    have g1 : n2 D.sys.P (D.Gs s) ^ 2 / (C * W) ≤ (gco D.t s ^ 2 + K1 * √D.X) / (C * W) := div_le_div_of_nonneg_right (h1 D) (by positivity)
    have g2 : n2 D.sys.P (shellOp D.sys.P (‖toC s‖ ^ 2) (D.Gs s)) ≤ √K2 * √D.X := by
      rw [← Real.sqrt_mul k2]; exact Real.le_sqrt_of_sq_le (h2 D)
    have g3 : 10 ^ 14 / (C * W) * (n2 D.sys.P (D.Gs s) * n2 D.sys.P (shellOp D.sys.P (‖toC s‖ ^ 2) (D.Gs s))) ≤ 10 ^ 14 / (C * W) * (B * (√K2 * √D.X)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hB D) g2 (n2_nonneg _ _) b0) (by positivity)
    have g4 : 10 ^ 14 / C ^ 2 * n2 D.sys.P (D.Gs s) ^ 2 ≤ 10 ^ 14 / C ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (n2_nonneg _ _) (hB D) 2) (by positivity)
    have e1 : (gco D.t s ^ 2 + K1 * √D.X) / (C * W) = 4 * (gco D.t s ^ 2 / (4 * W) / C) + K1 / W * √D.X / C := by field_simp
    have e2 : 10 ^ 14 / (C * W) * (B * (√K2 * √D.X)) = 10 ^ 14 / W * (B * √K2) * √D.X / C := by field_simp
    have e3 : (K1 / W + 10 ^ 14 / W * (B * √K2) + 10 ^ 14 * B ^ 2) * (√D.X + D.X) / C = K1 / W * √D.X / C + 10 ^ 14 / W * (B * √K2) * √D.X / C + 10 ^ 14 * B ^ 2 * √D.X / C
      + (K1 / W + 10 ^ 14 / W * (B * √K2) + 10 ^ 14 * B ^ 2) * D.X / C := by ring
    have e4 : (K1 / W + 10 ^ 14 / W * (B * √K2) + 10 ^ 14 * B ^ 2) / C ^ 2 = (K1 / W + 10 ^ 14 / W * (B * √K2)) / C ^ 2 + 10 ^ 14 / C ^ 2 * B ^ 2 := by ring
    rw [h5, e3, e4]
    rw [e1] at g1
    rw [e2] at g3
    have p1 : 0 ≤ K1 / W * √D.X / C := by positivity
    have p2 : 0 ≤ 10 ^ 14 / W * (B * √K2) * √D.X / C := by positivity
    have p3 : 0 ≤ 10 ^ 14 * B ^ 2 * √D.X / C := by positivity
    have p4 : 0 ≤ (K1 / W + 10 ^ 14 / W * (B * √K2) + 10 ^ 14 * B ^ 2) * D.X / C := by positivity
    have p5 : 0 ≤ (K1 / W + 10 ^ 14 / W * (B * √K2)) / C ^ 2 := by positivity
    have p6 : 0 ≤ 10 ^ 14 / C ^ 2 * B ^ 2 := by positivity
    linarith

lemma c0_pos' (h : 4 / 141 < t₁) : 0 < c0 t₁ := by
  unfold c0; have h : 0 < 141 * t₁ - 4 := by linarith
  positivity

lemma final_alg {c1 K x EP EL ED c0 C : ℝ} (hc1 : 0 < c1) (hx : 0 ≤ x) (hEL : 0 ≤ EL) (hX : x ^ 2 = EP + EL) (hED : c1 * EP ≤ c0 * ED)
    (hC1 : 2 * c1 ≤ C) (hC2 : 4 * K / c1 ≤ C) (hC0 : 0 < C) :
    c1 / 2 * x ^ 2 + C / 2 * EL - (K ^ 2 / c1 + K) / C ^ 2 ≤ c0 * ED + C * EL - (K * (x + x ^ 2) / C + K / C ^ 2) := by
  have h1 : K * x / C ≤ c1 / 4 * x ^ 2 + K ^ 2 / c1 / C ^ 2 := by
    have e : c1 / 4 * x ^ 2 + K ^ 2 / c1 / C ^ 2 - K * x / C = (c1 / 2 * x - K / C) ^ 2 / c1 := by field_simp; ring
    have := div_nonneg (sq_nonneg (c1 / 2 * x - K / C)) hc1.le
    linarith
  have h2 : K * x ^ 2 / C ≤ c1 / 4 * x ^ 2 := by
    rw [div_le_iff₀ hC0]
    have h3 : 4 * K ≤ C * c1 := (div_le_iff₀ hc1).1 hC2
    nlinarith [sq_nonneg x]
  have h3 : c1 * x ^ 2 + C / 2 * EL ≤ c0 * ED + C * EL := by rw [hX]; nlinarith
  have e1 : K * (x + x ^ 2) / C = K * x / C + K * x ^ 2 / C := by ring
  have e2 : (K ^ 2 / c1 + K) / C ^ 2 = K ^ 2 / c1 / C ^ 2 + K / C ^ 2 := by ring
  rw [e1, e2]; linarith

/-- **the lower bound of Theorem 9.5**, with the control of `𝔼|p(a)|²` and `𝔼(Lu)²` -/
theorem lower (h0 : 4 / 141 < t₁) : ∃ c K C₀ : ℝ, 0 < c ∧ 0 ≤ K ∧ 10 ^ 7 ≤ C₀ ∧ ∀ (D : Dat.{u} M t₁), elast D.sys.P D.φ ≠ ∞ → ∀ C : ℝ, C₀ ≤ C →
    eOf D.t - e1 D.t / C + c * D.X + C / 2 * D.EL - K / C ^ 2 ≤ C * (elast D.sys.P D.φ).toReal + energyF D.sys.P (rOf D.t) D.φ := by
  classical
  choose! K hK hb using fun s (hs : s ∈ TF) => term_bound (M := M) (t₁ := t₁) hs
  obtain ⟨KE, kE, hE⟩ := EP_le (M := M) (t₁ := t₁)
  have hc := c0_pos' h0
  set c1 := c0 t₁ / (KE + 1)
  have hc1 : 0 < c1 := by positivity
  set KK := ∑ s ∈ TF, K s
  have hKK : 0 ≤ KK := Finset.sum_nonneg hK
  refine ⟨c1 / 2, KK ^ 2 / c1 + KK, max (10 ^ 7) (max (2 * c1) (4 * KK / c1)), by positivity, by positivity, le_max_left _ _, fun D el C hC => ?_⟩
  have hC1 : 10 ^ 7 ≤ C := (le_max_left _ _).trans hC
  have hC2 : 2 * c1 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  have hC3 : 4 * KK / c1 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans hC
  have hC0 : 0 < C := by linarith
  have h1 := D.total_split el hC1
  have h2 : 1 / 4 * ∑ s ∈ TF, ∫ k, iA C k ∂((R2 D.sys.P).spec (cl D.sys.P (D.Gs s))) ≤ e1 D.t / C + KK * (√D.X + D.X) / C + KK / C ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun s hs => hb s hs D C hC1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul]
    have := div_le_div_of_nonneg_right (bs_sum D.t) hC0.le
    linarith
  have h3 : c1 * D.EP ≤ c0 t₁ * D.ED := by
    have h4 : c1 * D.EP ≤ c1 * ((KE + 1) * D.ED) := mul_le_mul_of_nonneg_left ((hE D).trans (mul_le_mul_of_nonneg_right (by linarith) D.ED_nonneg)) hc1.le
    refine h4.trans (le_of_eq ?_)
    simp only [c1]; field_simp
  have h4 := final_alg (K := KK) hc1 (Real.sqrt_nonneg D.X) D.EL_nonneg (by rw [Real.sq_sqrt D.X_nonneg, X]) h3 hC2 hC3 hC0
  rw [Real.sq_sqrt D.X_nonneg] at h4
  linarith
end Dat
end Dodecagonal
