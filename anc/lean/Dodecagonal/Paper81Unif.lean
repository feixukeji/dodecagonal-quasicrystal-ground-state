import Dodecagonal.Paper81Thm

/-! # Theorem 8.1 with constants that do not depend on `t`

`Σ_t` is affine in the data, so the two endpoints `t = 4/141` and `t = 22/705` suffice. -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap ENNReal InnerProductSpace
open Rep

namespace P81
section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}

lemma mult_mix {h h' : ℝ → ℝ} (a : Lb h) (b : Lb h') {f : X} {s : Set ℂ} (hf : R.Con f s) (hs : s ⊆ Bal) (θ : ℝ) (g : X) :
    (⟪g, mult R (fun τ => (1 - θ) * h τ + θ * h' τ) f⟫_ℂ).re = (1 - θ) * (⟪g, mult R h f⟫_ℂ).re + θ * (⟪g, mult R h' f⟫_ℂ).re := by
  have hc : ∀ c : ℝ, Lb fun _ => c := fun c => ⟨measurable_const, |c|, fun _ _ _ => le_rfl⟩
  have hl : Lb fun τ => (1 - θ) * h τ + θ * h' τ := by
    obtain ⟨m1, C, h1⟩ := (hc (1 - θ)).mul a
    obtain ⟨m2, C', h2⟩ := (hc θ).mul b
    exact ⟨m1.add m2, C + C', fun τ h3 h4 => (abs_add_le _ _).trans (add_le_add (h1 τ h3 h4) (h2 τ h3 h4))⟩
  rw [mult_bd hl hf hs, mult_bd a hf hs, mult_bd b hf hs]
  have e : bd (fun τ => (1 - θ) * h τ + θ * h' τ) = fun k => (1 - θ) * bd h k + θ * bd h' k := by
    funext k
    by_cases hk : k ∈ Bal
    · simp only [bd, indicator_of_mem hk]
    · simp only [bd, indicator_of_notMem hk, mul_zero, add_zero]
  rw [e, R.rs_add (bmr_smul a.bmr _) (bmr_smul b.bmr _), rs_smul' a.bmr, rs_smul' b.bmr, inner_add_right, inner_smul_right, inner_smul_right, add_re, re_ofReal_mul, re_ofReal_mul]

/-- `Σ_t` is affine in the data -/
lemma SigV_mix {D D' : Data} {t t' : ℝ} (g : D.Good t) (g' : D'.Good t') (hN : D'.N = D.N) (θ : ℝ) {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) {X1 Xq X1' Xq' : ℝ → Fin 3 → ℝ}
    (l1 : ∀ i, Lb fun τ => X1 τ i) (lq : ∀ i, Lb fun τ => Xq τ i) (l1' : ∀ i, Lb fun τ => X1' τ i) (lq' : ∀ i, Lb fun τ => Xq' τ i)
    (u v : X) {B : Fin 3 → X} {J : X} (hB : ∀ i, R.Con (B i) (Scp i)) (hJ : R.Con J (Scp 2)) (Z : ℕ → Fin 2 → X) :
    SigV R (Data.mix θ D D') ((1 - θ) * t + θ * t') χ₀ (fun τ i => (1 - θ) * X1 τ i + θ * X1' τ i) (fun τ i => (1 - θ) * Xq τ i + θ * Xq' τ i) u v B J Z
      = (1 - θ) * SigV R D t χ₀ X1 Xq u v B J Z + θ * SigV R D' t' χ₀ X1' Xq' u v B J Z := by
  obtain ⟨d, hd, -⟩ := g.dl
  obtain ⟨d', hd', -⟩ := g'.dl
  have ne : (Polynomial.C 2 * Data.w : Polynomial ℝ) ≠ 0 := mul_ne_zero (by simp) Data.w_ne
  have e1 : D.δ = d := by rw [Data.δ, hd]; exact mul_div_cancel_left₀ _ ne
  have e2 : D'.δ = d' := by rw [Data.δ, hd']; exact mul_div_cancel_left₀ _ ne
  have e3 : (Data.mix θ D D').δ = Polynomial.C (1 - θ) * d + Polynomial.C θ * d' := by
    have : (Data.mix θ D D').g1q - (Data.mix θ D D').hD = Polynomial.C 2 * Data.w * (Polynomial.C (1 - θ) * d + Polynomial.C θ * d') := by
      have a4 : (Data.mix θ D D').hD = Polynomial.C (1 - θ) * D.hD + Polynomial.C θ * D'.hD := rfl
      rw [Data.mix_g1q θ hN, a4]
      linear_combination Polynomial.C (1 - θ) * hd + Polynomial.C θ * hd'
    rw [Data.δ, this]; exact mul_div_cancel_left₀ _ ne
  have s1 : ∑ i, (⟪u, mult R (fun τ => (1 - θ) * X1 τ i + θ * X1' τ i) (B i)⟫_ℂ).re = (1 - θ) * ∑ i, (⟪u, mult R (fun τ => X1 τ i) (B i)⟫_ℂ).re + θ * ∑ i, (⟪u, mult R (fun τ => X1' τ i) (B i)⟫_ℂ).re := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => mult_mix (l1 i) (l1' i) (hB i) (Scp_bal i) θ u
  have sq : ∑ i, (⟪v, mult R (fun τ => (1 - θ) * Xq τ i + θ * Xq' τ i) (B i)⟫_ℂ).re = (1 - θ) * ∑ i, (⟪v, mult R (fun τ => Xq τ i) (B i)⟫_ℂ).re + θ * ∑ i, (⟪v, mult R (fun τ => Xq' τ i) (B i)⟫_ℂ).re := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => mult_mix (lq i) (lq' i) (hB i) (Scp_bal i) θ v
  have eG : ∀ i j, (fun τ => Gt (Data.mix θ D D') χ₀ τ i j) = fun τ => (1 - θ) * Gt D χ₀ τ i j + θ * Gt D' χ₀ τ i j := fun i j => by
    funext τ
    have k : (Data.mix θ D D').K3 τ i j = (1 - θ) * D.K3 τ i j + θ * D'.K3 τ i j := by
      have h0 := fun i j => congrFun (congrFun (Data.mix_K θ hN τ) i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h0
      simp only [Data.K3, h0]
      fin_cases i <;> fin_cases j <;> simp
    simp only [Gt, Matrix.sub_apply, Matrix.smul_apply, Data.mix_G θ hN, Matrix.add_apply, smul_eq_mul, k]
    ring
  have s2 : ∑ i, ∑ j, (⟪B i, mult R (fun τ => Gt (Data.mix θ D D') χ₀ τ i j) (B j)⟫_ℂ).re
      = (1 - θ) * ∑ i, ∑ j, (⟪B i, mult R (fun τ => Gt D χ₀ τ i j) (B j)⟫_ℂ).re + θ * ∑ i, ∑ j, (⟪B i, mult R (fun τ => Gt D' χ₀ τ i j) (B j)⟫_ℂ).re := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eG]
    exact mult_mix (lb_Gt hχ i j) (lb_Gt hχ i j) (hB j) (Scp_bal j) θ (B i)
  have s3 : (⟪J, mult R (fun τ => (Data.mix θ D D').δ.eval τ) J⟫_ℂ).re = (1 - θ) * (⟪J, mult R (fun τ => D.δ.eval τ) J⟫_ℂ).re + θ * (⟪J, mult R (fun τ => D'.δ.eval τ) J⟫_ℂ).re := by
    have : (fun τ => (Data.mix θ D D').δ.eval τ) = fun τ => (1 - θ) * D.δ.eval τ + θ * D'.δ.eval τ := by
      funext τ; rw [e1, e2, e3]; simp
    rw [this]
    exact mult_mix (Lb.of_cont D.δ.continuous) (Lb.of_cont D'.δ.continuous) hJ (Scp_bal 2) θ J
  have s4 : ∑ n ∈ (Data.mix θ D D').evn, ∑ i, ∑ j, (Data.mix θ D D').Kn n i j * (⟪Z n i, Z n j⟫_ℂ).re
      = (1 - θ) * ∑ n ∈ D.evn, ∑ i, ∑ j, D.Kn n i j * (⟪Z n i, Z n j⟫_ℂ).re + θ * ∑ n ∈ D'.evn, ∑ i, ∑ j, D'.Kn n i j * (⟪Z n i, Z n j⟫_ℂ).re := by
    have h1 : D'.evn = D.evn := by rw [Data.evn, Data.evn, hN]
    have h2 : (Data.mix θ D D').evn = D.evn := rfl
    rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Data.mix_Kn θ hN n]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
  have b1 : (Data.mix θ D D').b₁ = (1 - θ) * D.b₁ + θ * D'.b₁ := rfl
  have b2 : (Data.mix θ D D').b_q = (1 - θ) * D.b_q + θ * D'.b_q := rfl
  simp only [SigV, s1, sq, s2, s3, s4, Data.g₀1, Data.g₀q, b1, b2]
  ring
end

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {ψ a b : Lp ℂ 4 P} {η η' : ℝ}

lemma NearShell.mono (n : NearShell P η ψ a b) (h : η ≤ η') : NearShell P η' ψ a b :=
  ⟨n.real, n.sum, n.ca.mono fun k (hk : |‖k‖ - 1| ≤ η) => show |‖k‖ - 1| ≤ η' from hk.trans h, n.cb.mono fun k (hk : |‖k‖ - q| ≤ η) => show |‖k‖ - q| ≤ η' from hk.trans h⟩
lemma NearShell.vec (n : NearShell P η ψ a b) (hη : η ≤ 1 / 1000000) : Vec (R2 P) η (incl P a) (incl P b) (BB P a b) (JJ P a b) (cl P 1) := by
  obtain ⟨ea, eb⟩ := n.eq hη
  obtain ⟨g, x, y, S⟩ := exists_seq n.real
  have hv := vec_of (η := η) S (by rw [← ea]; exact n.ca) (by rw [← eb]; exact n.cb)
  rwa [← ea, ← eb] at hv

lemma Sigma_mix (n : NearShell P η ψ a b) (hη : η ≤ 1 / 1000000) {D D' : Data} {t t' : ℝ} (g : D.Good t) (g' : D'.Good t') (hN : D'.N = D.N) (θ : ℝ) {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) (X1 Xq X1' Xq' : Fin 3 → Polynomial ℝ) :
    Sigma P (Data.mix θ D D') ((1 - θ) * t + θ * t') χ₀ (fun τ i => (Polynomial.C (1 - θ) * X1 i + Polynomial.C θ * X1' i).eval τ) (fun τ i => (Polynomial.C (1 - θ) * Xq i + Polynomial.C θ * Xq' i).eval τ) a b
      = (1 - θ) * Sigma P D t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) a b + θ * Sigma P D' t' χ₀ (fun τ i => (X1' i).eval τ) (fun τ i => (Xq' i).eval τ) a b := by
  have h := n.vec hη
  have c : ∀ F : Polynomial ℝ, Lb fun τ => F.eval τ := fun F => Lb.of_cont F.continuous
  have := SigV_mix g g' hN θ hχ (X1 := fun τ i => (X1 i).eval τ) (Xq := fun τ i => (Xq i).eval τ) (X1' := fun τ i => (X1' i).eval τ) (Xq' := fun τ i => (Xq' i).eval τ)
    (fun i => c _) (fun i => c _) (fun i => c _) (fun i => c _) (incl P a) (incl P b) h.hB h.hJ (ZZ P χ₀ a b)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  exact this
lemma PtF_mix (θ t t' : ℝ) (ψ : Lp ℂ 4 P) : PtF P ((1 - θ) * t + θ * t') ψ = (1 - θ) * PtF P t ψ + θ * PtF P t' ψ := by
  simp only [PtF]; ring
end

lemma mix_zero (D D' : Data) : Data.mix 0 D D' = D := by
  cases D; simp [Data.mix]
lemma mix_one (D D' : Data) (hN : D'.N = D.N) : Data.mix 1 D D' = D' := by
  cases D; cases D'; simp only at hN; subst hN; simp [Data.mix]
lemma Dt_one : Dt (4 / 141) = D₁ := by rw [Dt, show tht (4 / 141) = 0 by norm_num [tht], mix_zero]
lemma Dt_two : Dt (22 / 705) = D₂ := by rw [Dt, show tht (22 / 705) = 1 by norm_num [tht], mix_one D₁ D₂ rfl]

/-- **Theorem 8.1** with `η` and `K` that do not depend on `t` (nor on the field) -/
theorem main_unif {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) : ∃ η K : ℝ, 0 < η ∧ η ≤ 1 / 1000000 ∧ 0 ≤ K ∧ ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 →
    ∃ (X1 Xq : Fin 3 → Polynomial ℝ), (∀ i, (X1 i).natDegree ≤ 2) ∧ (∀ i, (Xq i).natDegree ≤ 2) ∧ (fun i => (X1 i).eval 1) = (Dt t).x1 ∧ (fun i => (Xq i).eval (q ^ 2)) = (Dt t).xq ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (ψ a b : Lp ℂ 4 P), NearShell P η ψ a b →
        0 ≤ Sigma P (Dt t) t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) a b
        ∧ (eLpNorm (ψ : Ω → ℂ) 6 P ≠ ∞ → |PtF P t ψ - Sigma P (Dt t) t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) a b| ≤ K * rhoD P a b * ((eLpNorm (ψ : Ω → ℂ) 6 P).toReal ^ 3 + (eLpNorm (ψ : Ω → ℂ) 4 P).toReal ^ 2))
        ∧ (rhoD P a b = 0 → PtF P t ψ = Sigma P (Dt t) t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) a b) := by
  obtain ⟨X1, Xq, η₁, K₁, d1, dq, x1, xq, hη₁, hK₁, H₁⟩ := main.{u} (t := 4 / 141) le_rfl (by norm_num) hχ
  obtain ⟨X1', Xq', η₂, K₂, d1', dq', x1', xq', hη₂, hK₂, H₂⟩ := main.{u} (t := 22 / 705) (by norm_num) le_rfl hχ
  rw [Dt_one] at x1 xq H₁
  rw [Dt_two] at x1' xq' H₂
  refine ⟨min (1 / 1000000) (min η₁ η₂), max K₁ K₂, lt_min (by norm_num) (lt_min hη₁ hη₂), min_le_left _ _, hK₁.trans (le_max_left _ _), fun t ht1 ht2 => ?_⟩
  obtain ⟨p1, p2⟩ := tht_bds ht1 ht2
  set θ := tht t with hθ
  have et : (1 - θ) * (4 / 141) + θ * (22 / 705) = t := by rw [hθ]; unfold tht; ring
  have eD : Dt t = Data.mix θ D₁ D₂ := rfl
  have hdeg : ∀ {F F' : Polynomial ℝ}, F.natDegree ≤ 2 → F'.natDegree ≤ 2 → (Polynomial.C (1 - θ) * F + Polynomial.C θ * F').natDegree ≤ 2 := fun h h' =>
    Polynomial.natDegree_add_le_of_degree_le ((Polynomial.natDegree_C_mul_le _ _).trans h) ((Polynomial.natDegree_C_mul_le _ _).trans h')
  refine ⟨fun i => Polynomial.C (1 - θ) * X1 i + Polynomial.C θ * X1' i, fun i => Polynomial.C (1 - θ) * Xq i + Polynomial.C θ * Xq' i, fun i => hdeg (d1 i) (d1' i), fun i => hdeg (dq i) (dq' i), ?_, ?_,
    fun Ω _ _ _ P _ _ ψ a b n => ?_⟩
  · funext i
    have h1 := congrFun x1 i
    have h2 := congrFun x1' i
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h1 h2 ⊢
    rw [h1, h2, eD]
    fin_cases i <;> simp [Data.x1, Data.mix] <;> ring
  · funext i
    have h1 := congrFun xq i
    have h2 := congrFun xq' i
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h1 h2 ⊢
    rw [h1, h2, eD]
    fin_cases i <;> simp [Data.xq, Data.mix] <;> ring
  · obtain ⟨a1, a2, a3⟩ := H₁ Ω P ψ a b (n.mono ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨b1, b2, b3⟩ := H₂ Ω P ψ a b (n.mono ((min_le_right _ _).trans (min_le_right _ _)))
    have eS := Sigma_mix n (min_le_left _ _) good₁ good₂ rfl θ hχ X1 Xq X1' Xq'
    have eP := PtF_mix (P := P) θ (4 / 141) (22 / 705) ψ
    rw [et] at eS eP
    rw [eD, eS, eP]
    refine ⟨add_nonneg (mul_nonneg p2 a1) (mul_nonneg p1 b1), fun h6 => ?_, fun h0 => by rw [a3 h0, b3 h0]⟩
    set S₁ := Sigma P D₁ (4 / 141) χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) a b
    set S₂ := Sigma P D₂ (22 / 705) χ₀ (fun τ i => (X1' i).eval τ) (fun τ i => (Xq' i).eval τ) a b
    set N := (eLpNorm (ψ : Ω → ℂ) 6 P).toReal ^ 3 + (eLpNorm (ψ : Ω → ℂ) 4 P).toReal ^ 2
    have hN : 0 ≤ rhoD P a b * N := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (pow_nonneg ENNReal.toReal_nonneg _) (sq_nonneg _))
    have c1 : |PtF P (4 / 141) ψ - S₁| ≤ max K₁ K₂ * (rhoD P a b * N) := (a2 h6).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hN)
    have c2 : |PtF P (22 / 705) ψ - S₂| ≤ max K₁ K₂ * (rhoD P a b * N) := (b2 h6).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hN)
    have e : (1 - θ) * PtF P (4 / 141) ψ + θ * PtF P (22 / 705) ψ - ((1 - θ) * S₁ + θ * S₂) = (1 - θ) * (PtF P (4 / 141) ψ - S₁) + θ * (PtF P (22 / 705) ψ - S₂) := by ring
    rw [e, mul_assoc (max K₁ K₂)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg p1, abs_of_nonneg p2]
    have k1 := mul_le_mul_of_nonneg_left c1 p2
    have k2 := mul_le_mul_of_nonneg_left c2 p1
    linarith
end P81
end Dodecagonal
