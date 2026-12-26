import Dodecagonal.Paper81End

/-! # Theorem 8.1 (b) for smooth bounded fields, with Hölder norms -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap ENNReal InnerProductSpace
open Rep ZP

namespace P81

section vec
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}
lemma fm_mix {h p φ : ℝ → ℝ} {c d : ℝ} (lh : Lb h) (lp : Lb p) (lφ : Lb φ) (e : ∀ τ, 0 ≤ τ → φ τ = c * h τ + d * p τ) (f : X) {g : X} (hg : R.Con g Bal) : fm R φ f g = c * fm R h f g + d * fm R p f g := by
  have lc : ∀ c : ℝ, Lb fun _ => c := fun c => Lb.of_cont continuous_const
  have ld : Lb fun τ => (-d) * p τ := (lc (-d)).mul lp
  have h1 := fm_comb (R := R) (c := c) lh lφ ((lc d).mul lp) (fun τ h0 => by rw [e τ h0]; ring) f hg
  have h2 := fm_scale (R := R) (c := d) lp ((lc d).mul lp) (fun τ _ => rfl) f hg
  rw [h1, h2]; ring

lemma Q4V_mix (θ : ℝ) {D D' : Data} (hN : D'.N = D.N) (hδ : (Data.mix θ D D').δ = Polynomial.C (1 - θ) * D.δ + Polynomial.C θ * D'.δ) {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) {B : Fin 3 → X} {J : X} (hB : ∀ i, R.Con (B i) Bal) (hJ : R.Con J Bal)
    (Z : ℕ → Fin 2 → X) : Q4V R (Data.mix θ D D') χ₀ B J Z = (1 - θ) * Q4V R D χ₀ B J Z + θ * Q4V R D' χ₀ B J Z := by
  have lP : ∀ F : Polynomial ℝ, Lb fun τ => F.eval τ := fun F => Lb.of_cont F.continuous
  have e1 : ∀ i j, fm R (fun τ => Gt (Data.mix θ D D') χ₀ τ i j) (B i) (B j) = (1 - θ) * fm R (fun τ => Gt D χ₀ τ i j) (B i) (B j) + θ * fm R (fun τ => Gt D' χ₀ τ i j) (B i) (B j) := fun i j =>
    fm_mix (lb_Gt hχ i j) (lb_Gt hχ i j) (lb_Gt hχ i j) (fun τ _ => by
      have k3 : (Data.mix θ D D').K3 τ i j = (1 - θ) * D.K3 τ i j + θ * D'.K3 τ i j := by
        have := Data.mix_K θ hN τ
        fin_cases i <;> fin_cases j <;> simp [Data.K3, this]
      change (Data.mix θ D D').G τ i j - χ₀ τ ^ 2 * (Data.mix θ D D').K3 τ i j = (1 - θ) * (D.G τ i j - χ₀ τ ^ 2 * D.K3 τ i j) + θ * (D'.G τ i j - χ₀ τ ^ 2 * D'.K3 τ i j)
      rw [k3, Data.mix_G θ hN]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring) _ (hB j)
  have e2 : fm R (fun τ => (Data.mix θ D D').δ.eval τ) J J = (1 - θ) * fm R (fun τ => D.δ.eval τ) J J + θ * fm R (fun τ => D'.δ.eval τ) J J :=
    fm_mix (lP _) (lP _) (lP _) (fun τ _ => by rw [hδ]; simp) _ hJ
  have e3 : D'.evn = D.evn := by rw [Data.evn, Data.evn, hN]
  have e3' : (Data.mix θ D D').evn = D.evn := rfl
  have e4 : ∑ n ∈ (Data.mix θ D D').evn, ∑ i, ∑ j, (Data.mix θ D D').Kn n i j * (⟪Z n i, Z n j⟫_ℂ).re
      = (1 - θ) * ∑ n ∈ D.evn, ∑ i, ∑ j, D.Kn n i j * (⟪Z n i, Z n j⟫_ℂ).re + θ * ∑ n ∈ D'.evn, ∑ i, ∑ j, D'.Kn n i j * (⟪Z n i, Z n j⟫_ℂ).re := by
    rw [e3, e3', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Data.mix_Kn θ hN n]
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  simp only [fm] at e1 e2
  rw [Q4V, Q4V, Q4V, e4, e2]
  simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end vec

lemma dl_poly {R : Raw} {bt gm : Z3} (v : R.Valid) (v2 : R.Valid2 bt gm) : (ofRaw R bt gm).g1q - (ofRaw R bt gm).hD = Polynomial.C 2 * Data.w * (ofRaw R bt gm).δ := by
  have h : (ofRaw R bt gm).δ = Polynomial.C (1 / (R.L : ℝ)) * ZP.P R.dl := by
    rw [Data.δ, dl_eq v v2, mul_div_cancel_left₀]
    exact mul_ne_zero (Polynomial.C_ne_zero.2 two_ne_zero) Data.w_ne
  rw [h, ← dl_eq v v2]
lemma dl_mix (θ : ℝ) : (Data.mix θ D₁ D₂).δ = Polynomial.C (1 - θ) * D₁.δ + Polynomial.C θ * D₂.δ := by
  have h1 := dl_poly CData1.valid CData1.valid2
  have h2 := dl_poly CData2.valid CData2.valid2
  change D₁.g1q - D₁.hD = Polynomial.C 2 * Data.w * D₁.δ at h1
  change D₂.g1q - D₂.hD = Polynomial.C 2 * Data.w * D₂.δ at h2
  have h3 : (Data.mix θ D₁ D₂).g1q - (Data.mix θ D₁ D₂).hD = Polynomial.C 2 * Data.w * (Polynomial.C (1 - θ) * D₁.δ + Polynomial.C θ * D₂.δ) := by
    rw [Data.mix_g1q (D := D₁) (D' := D₂) θ rfl]
    change _ - (Polynomial.C (1 - θ) * D₁.hD + Polynomial.C θ * D₂.hD) = _
    change _ = Polynomial.C 2 * Data.w * (Polynomial.C (1 - θ) * D₁.δ + Polynomial.C θ * D₂.δ)
    linear_combination Polynomial.C (1 - θ) * h1 + Polynomial.C θ * h2
  rw [Data.δ, h3, mul_div_cancel_left₀]
  exact mul_ne_zero (Polynomial.C_ne_zero.2 two_ne_zero) Data.w_ne

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {a b : smAlg Ω}
lemma con_VB (n : Near2 a b) (i : Fin 3) : (R2 P).Con (VB P a b i) Bal := by
  fin_cases i
  · exact con_same n false
  · exact con_same n true
  · exact (con_ab' n).smul mBal _
lemma con_VJ (n : Near2 a b) : (R2 P).Con (VJ P a b) Bal := (con_jj n).smul mBal _
end

/-- the quartic part of `Σ_t` for one certificate -/
lemma Q4_one {R : Raw} {bt gm : Z3} (v : R.Valid) (v2 : R.Valid2 bt gm) {t : ℝ} (hT : (R.T : ℝ) = 3 * t * R.L) {χ₀ : ℝ → ℝ} (hχ : Chi χ₀)
    {e₀ e₁ : ℝ} (h0 : 0 < e₀) (h0' : e₀ ≤ 1) (h1 : 0 < e₁) (h1' : e₁ ≤ 1) (hs : e₀ + 3 * e₁ = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω), Near2 a b →
      |Q4V (R2 P) (ofRaw R bt gm) χ₀ (VB P a b) (VJ P a b) (VZ P χ₀ a b) - t * ((fieldTr P).tr ((a + b) * (a + b) * (a + b) * (a + b))).re| ≤ K * (Ed P e₀ a b * Es P e₁ a b ^ 3) := by
  set Ce := Raw.mkCert v with hCe
  have hL := Ce.hL
  obtain ⟨K1, hK1, E1⟩ := (Ce.nul_Q4.{u}).est h0 h0' h1 h1' (by push_cast; linarith)
  have s1 : sq' false = 1 := by rw [sq', rsq_f, div_one]
  have s2 : sq' true = 1 / rr := rfl
  obtain ⟨K2, hK2, E2⟩ := Lam_est.{u} hχ Ce.c0 (k := Ce.k1) (M := Ce.M) (κ := Ce.κ1) (t := false) (t' := false) (Or.inl rfl) (by rw [rsq_f, mul_one]; exact Ce.hk1) h0 h0' h1 h1' hs
  obtain ⟨K3, hK3, E3⟩ := Lam_est.{u} hχ Ce.c0 (k := Ce.kq) (M := Ce.M) (κ := Ce.κq) (t := true) (t' := true) (Or.inr rfl) (by rw [rsq_t]; exact Ce.hkq) h0 h0' h1 h1' hs
  obtain ⟨K4, hK4, E4⟩ := Lam_est.{u} hχ Ce.c0 (k := Ce.km) (M := Ce.M) (κ := Ce.κm) (t := false) (t' := true) (Or.inl rfl) (by rw [rsq_f, rsq_t, mul_one]; exact Ce.hkm) h0 h0' h1 h1' hs
  refine ⟨(K1 + K2 + K3 + 2 * K4) / R.L, div_nonneg (by positivity) hL.le, fun Ω _ _ _ P _ _ a b n => ?_⟩
  have q1 := (Complex.abs_re_le_norm _).trans (E1 Ω P a b n)
  have q2 := E2 Ω P a b n
  have q3 := E3 Ω P a b n
  have q4 := E4 Ω P a b n
  rw [s1, cond_false] at q2
  rw [s2, cond_true] at q3
  rw [s1, s2, cond_true, cond_false] at q4
  have key := Q4_end (P := P) v v2 hχ n
  have hT' : ((R.T : ℝ) : ℂ) / 3 = ((t * R.L : ℝ) : ℂ) := by rw [hT]; push_cast; ring
  rw [sub_re, hT', re_ofReal_mul] at q1
  change _ ≤ K1 * (Ed P e₀ a b * Es P e₁ a b ^ 3) at q1
  set X := Ed P e₀ a b * Es P e₁ a b ^ 3
  rw [← hCe] at key
  set Y := Q4V (R2 P) (ofRaw R bt gm) χ₀ (VB P a b) (VJ P a b) (VZ P χ₀ a b)
  set m := ((fieldTr P).tr ((a + b) * (a + b) * (a + b) * (a + b))).re
  have e : (R.L : ℝ) * |Y - t * m| ≤ (K1 + K2 + K3 + 2 * K4) * X := by
    rw [show (R.L : ℝ) * |Y - t * m| = |(R.L : ℝ) * (Y - t * m)| by rw [abs_mul, abs_of_pos hL], show (R.L : ℝ) * (Y - t * m) = R.L * Y - t * R.L * m by ring, key]
    have a1 := abs_le.1 q1
    have a2 := abs_le.1 q2
    have a3 := abs_le.1 q3
    have a4 := abs_le.1 q4
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  rw [div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm]; exact e

/-- the quartic part of `Σ_t` -/
theorem Q4_est {t : ℝ} (ht1 : 4 / 141 ≤ t) (ht2 : t ≤ 22 / 705) {χ₀ : ℝ → ℝ} (hχ : Chi χ₀)
    {e₀ e₁ : ℝ} (h0 : 0 < e₀) (h0' : e₀ ≤ 1) (h1 : 0 < e₁) (h1' : e₁ ≤ 1) (hs : e₀ + 3 * e₁ = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω), Near2 a b →
      |Q4V (R2 P) (Dt t) χ₀ (VB P a b) (VJ P a b) (VZ P χ₀ a b) - t * ((fieldTr P).tr ((a + b) * (a + b) * (a + b) * (a + b))).re| ≤ K * (Ed P e₀ a b * Es P e₁ a b ^ 3) := by
  obtain ⟨K1, hK1, E1⟩ := Q4_one.{u} CData1.valid CData1.valid2 T1_eq hχ h0 h0' h1 h1' hs
  obtain ⟨K2, hK2, E2⟩ := Q4_one.{u} CData2.valid CData2.valid2 T2_eq hχ h0 h0' h1 h1' hs
  refine ⟨K1 + K2, by positivity, fun Ω _ _ _ P _ _ a b n => ?_⟩
  obtain ⟨h3, h4⟩ := tht_bds ht1 ht2
  have f1 := E1 Ω P a b n
  have f2 := E2 Ω P a b n
  have hX : 0 ≤ Ed P e₀ a b * Es P e₁ a b ^ 3 := mul_nonneg (Ed_nonneg _ _ _ _) (pow_nonneg (Es_nonneg _ _ _ _) _)
  set X := Ed P e₀ a b * Es P e₁ a b ^ 3
  have e : t = (1 - tht t) * (4 / 141) + tht t * (22 / 705) := by unfold tht; ring
  have key := Q4V_mix (R := R2 P) (tht t) (D := D₁) (D' := D₂) rfl (dl_mix _) hχ (con_VB n) (con_VJ n) (VZ P χ₀ a b)
  change Q4V (R2 P) (Dt t) χ₀ _ _ _ = _ at key
  rw [key]
  change |Q4V (R2 P) D₁ χ₀ _ _ _ - _| ≤ _ at f1
  change |Q4V (R2 P) D₂ χ₀ _ _ _ - _| ≤ _ at f2
  set Y1 := Q4V (R2 P) D₁ χ₀ (VB P a b) (VJ P a b) (VZ P χ₀ a b)
  set Y2 := Q4V (R2 P) D₂ χ₀ (VB P a b) (VJ P a b) (VZ P χ₀ a b)
  set m := ((fieldTr P).tr ((a + b) * (a + b) * (a + b) * (a + b))).re
  have e2 : (1 - tht t) * Y1 + tht t * Y2 - t * m = (1 - tht t) * (Y1 - 4 / 141 * m) + tht t * (Y2 - 22 / 705 * m) := by linear_combination (-m) * e
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg h4, add_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans f1) ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans f2)

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {a b : smAlg Ω}
/-- `Σ_t` for smooth bounded fields -/
noncomputable def SigS (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (D : Data) (t : ℝ) (χ₀ : ℝ → ℝ) (X1 Xq : Fin 3 → Polynomial ℝ) (a b : smAlg Ω) : ℝ :=
  SigV (R2 P) D t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) (cl P a) (cl P b) (VB P a b) (VJ P a b) (VZ P χ₀ a b)

lemma quad_eq (n : Near2 a b) : ((fieldTr P).tr ((a + b) * (a + b))).re = ‖cl P a‖ ^ 2 + ‖cl P b‖ ^ 2 := by
  have h1 : (fieldTr P).tr (a * b) = 0 := tr_zero mSs (con_ab n.pa n.pb) zero_Ss
  have h2 : ∀ {f : smAlg Ω}, cj f = f → ((fieldTr P).tr (f * f)).re = ‖cl P f‖ ^ 2 := fun {f} hf => by
    have := inner_cl (P := P) f f
    rw [hf] at this
    change (meanL P (f * f)).re = _
    rw [← this, inner_self_eq_norm_sq_to_K]; norm_cast
  have e : (a + b) * (a + b) = a * a + (2 : ℂ) • (a * b) + b * b := by simp only [Algebra.smul_def, map_ofNat]; ring
  rw [e, map_add, map_add, map_smul, h1, smul_zero, add_zero, add_re, h2 n.ra, h2 n.rb]

lemma cub_eq (n : Near2 a b) (X1 Xq : Fin 3 → Polynomial ℝ) :
    ∑ i, (⟪cl P a, mult (R2 P) (fun τ => (X1 i).eval τ) (VB P a b i)⟫_ℂ).re + ∑ i, (⟪cl P b, mult (R2 P) (fun τ => (Xq i).eval τ) (VB P a b i)⟫_ℂ).re = (C3 (fieldTr P) X1 Xq a b).re := by
  have lP : ∀ F : Polynomial ℝ, Lb fun τ => F.eval τ := fun F => Lb.of_cont F.continuous
  have ca : (R2 P).Con (cl P a) Bal := (con_a n.pa).mono (S1_Ss_a.trans ShA_bal)
  have cb : (R2 P).Con (cl P b) Bal := (con_b n.pb).mono (S1_Ss_b.trans ShA_bal)
  have caa : (R2 P).Con (cl P (a * a)) Bal := con_same n false
  have cbb : (R2 P).Con (cl P (b * b)) Bal := con_same n true
  have cab : (R2 P).Con (cl P (a * b)) Bal := con_ab' n
  have raa : cj (a * a) = a * a := by rw [cj_mul, n.ra]
  have rbb : cj (b * b) = b * b := by rw [cj_mul, n.rb]
  have rab : cj (a * b) = a * b := by rw [cj_mul, n.ra, n.rb]
  have bf : ∀ (F : Polynomial ℝ) (x y : smAlg Ω), cj y = y → (R2 P).Con (cl P x) Bal → (R2 P).Con (cl P y) Bal → ((fieldTr P).bl F x y).re = fm (R2 P) (fun τ => F.eval τ) (cl P x) (cl P y) := fun F x y hy hx hy' => by
    rw [bl_mult, hy]; exact mult_symm_re (lP F) hy' hx
  have h2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  change ∑ i, fm (R2 P) (fun τ => (X1 i).eval τ) (cl P a) (VB P a b i) + ∑ i, fm (R2 P) (fun τ => (Xq i).eval τ) (cl P b) (VB P a b i) = _
  have v0 : VB P a b 0 = cl P (a * a) := rfl
  have v1 : VB P a b 1 = cl P (b * b) := rfl
  have v2' : VB P a b 2 = ((2 : ℝ) : ℂ) • cl P (a * b) := rfl
  rw [Fin.sum_univ_three, Fin.sum_univ_three, v0, v1, v2', fm_smul_right (lP _) _ _ cab, fm_smul_right (lP _) _ _ cab, C3]
  simp only [add_re, h2]
  rw [bf _ _ _ raa ca caa, bf _ _ _ rbb ca cbb, bf _ _ _ rab ca cab, bf _ _ _ raa cb caa, bf _ _ _ rbb cb cbb, bf _ _ _ rab cb cab]
  ring
end

/-- **`|P_t - Σ_t| ≤ K (...)` for smooth bounded near-shell fields** -/
theorem Sig_est {t : ℝ} (ht1 : 4 / 141 ≤ t) (ht2 : t ≤ 22 / 705) {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) {X1 Xq : Fin 3 → Polynomial ℝ}
    (hx1 : (fun i => (X1 i).eval 1) = (Dt t).x1) (hxq : (fun i => (Xq i).eval rr) = (Dt t).xq)
    {e₀ e₁ : ℝ} (h0 : 0 < e₀) (h0' : e₀ ≤ 1) (h1 : 0 < e₁) (h1' : e₁ ≤ 1) (hs : e₀ + 3 * e₁ = 1)
    {d₀ d₁ : ℝ} (d0 : 0 < d₀) (d0' : d₀ ≤ 1) (d1 : 0 < d₁) (d1' : d₁ ≤ 1) (ds : d₀ + 2 * d₁ = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω), Near2 a b →
      |Pt P t (a + b) - SigS P (Dt t) t χ₀ X1 Xq a b| ≤ K * (Ed P e₀ a b * Es P e₁ a b ^ 3 + Ed P d₀ a b * Es P d₁ a b ^ 2) := by
  obtain ⟨K1, hK1, E1⟩ := Q4_est.{u} ht1 ht2 hχ h0 h0' h1 h1' hs
  obtain ⟨K2, hK2, E2⟩ := (nul_C3.{u} (X1 := X1) (Xq := Xq) (β := (Dt t).β) (γ := (Dt t).γ) hx1 hxq).est d0 d0' d1 d1' (by push_cast; linarith)
  refine ⟨K1 + K2, by positivity, fun Ω _ _ _ P _ _ a b n => ?_⟩
  have f1 := E1 Ω P a b n
  have f2 := (Complex.abs_re_le_norm _).trans (E2 Ω P a b n)
  change _ ≤ K2 * (Ed P d₀ a b * Es P d₁ a b ^ 2) at f2
  have hX : 0 ≤ Ed P e₀ a b * Es P e₁ a b ^ 3 := mul_nonneg (Ed_nonneg _ _ _ _) (pow_nonneg (Es_nonneg _ _ _ _) _)
  have hX' : 0 ≤ Ed P d₀ a b * Es P d₁ a b ^ 2 := mul_nonneg (Ed_nonneg _ _ _ _) (pow_nonneg (Es_nonneg _ _ _ _) _)
  set X := Ed P e₀ a b * Es P e₁ a b ^ 3
  set X' := Ed P d₀ a b * Es P d₁ a b ^ 2
  have h2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  rw [add_re, h2, ← cub_eq n] at f2
  have hq := quad_eq (P := P) n
  have g1 : (Dt t).g₀1 t = 12 - 282 * t - 2 * (Dt t).b₁ := rfl
  have gq : (Dt t).g₀q t = 12 - 282 * t - 2 * (Dt t).b_q := rfl
  rw [Q4V] at f1
  rw [Pt, SigS, SigV, hq, g1, gq]
  have a1 := abs_le.1 f1
  have a2 := abs_le.1 f2
  have m1 : 0 ≤ K1 * X' := mul_nonneg hK1 hX'
  have m2 : 0 ≤ K2 * X := mul_nonneg hK2 hX
  rw [abs_le]
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
end P81
end Dodecagonal
