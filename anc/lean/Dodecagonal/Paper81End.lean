import Dodecagonal.Paper81Dif
import Dodecagonal.Paper81Good

/-! # The quartic part of `Σ_t` for the two certificates -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap ENNReal InnerProductSpace
open Rep ZP

namespace P81

section vec
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)
/-- the quartic part of `Σ_t` -/
noncomputable def Q4V (D : Data) (χ₀ : ℝ → ℝ) (B : Fin 3 → X) (J : X) (Z : ℕ → Fin 2 → X) : ℝ :=
  ∑ i, ∑ j, (⟪B i, mult R (fun τ => Gt D χ₀ τ i j) (B j)⟫_ℂ).re + 4 * (⟪J, mult R (fun τ => D.δ.eval τ) J⟫_ℂ).re
    + ∑ n ∈ D.evn, ∑ i, ∑ j, D.Kn n i j * (⟪Z n i, Z n j⟫_ℂ).re
/-- `re ⟨f, h(-Δ) g⟩` -/
noncomputable def fm (h : ℝ → ℝ) (f g : X) : ℝ := (⟪f, mult R h g⟫_ℂ).re
variable {R}
lemma fm_comb {h p φ : ℝ → ℝ} {c : ℝ} (lh : Lb h) (lp : Lb p) (lφ : Lb φ) (e : ∀ τ, 0 ≤ τ → c * h τ = p τ - φ τ) (f : X) {g : X} (hg : R.Con g Bal) : c * fm R h f g = fm R p f g - fm R φ f g := by
  have e1 : (fun k => c * bd h k) = fun k => bd p k + (-1 : ℝ) * bd φ k := by
    funext k
    by_cases hk : k ∈ Bal
    · simp only [bd, indicator_of_mem hk]; rw [e _ (sq_nonneg _)]; ring
    · simp only [bd, indicator_of_notMem hk]; ring
  have e2 := congrArg (R.rs g) e1
  rw [rs_smul' lh.bmr, R.rs_add lp.bmr (bmr_smul lφ.bmr _), rs_smul' lφ.bmr] at e2
  have e3 := congrArg (fun x => (⟪f, x⟫_ℂ).re) e2
  simp only [inner_add_right, inner_smul_right, add_re, re_ofReal_mul] at e3
  rw [fm, fm, fm, mult_bd lh hg subset_rfl, mult_bd lp hg subset_rfl, mult_bd lφ hg subset_rfl, e3]; ring
lemma lb_zero : Lb fun _ => (0 : ℝ) := ⟨measurable_const, 0, fun _ _ _ => by simp⟩
lemma fm_zero (f : X) {g : X} (hg : R.Con g Bal) : fm R (fun _ => 0) f g = 0 := by
  have := fm_comb (c := 1) (h := fun _ => 0) (p := fun _ => 0) (φ := fun _ => 0) lb_zero lb_zero lb_zero (fun τ _ => by ring) f hg
  linarith
lemma fm_scale {h p : ℝ → ℝ} {c : ℝ} (lh : Lb h) (lp : Lb p) (e : ∀ τ, 0 ≤ τ → c * h τ = p τ) (f : X) {g : X} (hg : R.Con g Bal) : c * fm R h f g = fm R p f g := by
  rw [fm_comb lh lp lb_zero (fun τ h0 => by rw [e τ h0]; ring) f hg, fm_zero f hg, sub_zero]
lemma fm_symm {h : ℝ → ℝ} (lh : Lb h) {f g : X} (hf : R.Con f Bal) (hg : R.Con g Bal) : fm R h f g = fm R h g f := mult_symm_re lh hf hg
lemma fm_smul_left (h : ℝ → ℝ) (c : ℝ) (f g : X) : fm R h ((c : ℂ) • f) g = c * fm R h f g := by
  rw [fm, inner_smul_left, conj_ofReal, re_ofReal_mul]; rfl
lemma fm_smul_right {h : ℝ → ℝ} (lh : Lb h) (c : ℝ) (f : X) {g : X} (hg : R.Con g Bal) : fm R h f ((c : ℂ) • g) = c * fm R h f g := by
  rw [fm, mult_bd lh (hg.smul mBal _) subset_rfl, R.rs_vsmul lh.bmr, inner_smul_right, re_ofReal_mul, fm, mult_bd lh hg subset_rfl]
lemma fm_sq {χ : ℝ → ℝ} (l : Lb χ) {f g : X} (hf : R.Con f Bal) (hg : R.Con g Bal) : (⟪mult R χ f, mult R χ g⟫_ℂ).re = fm R (fun τ => χ τ ^ 2) f g := by
  have l2 : Lb fun τ => χ τ ^ 2 := by simpa only [sq] using l.mul l
  rw [mult_bd l hf subset_rfl, mult_bd l hg subset_rfl, R.rs_inner l.bmr l.bmr, fm, mult_bd l2 hg subset_rfl]
  congr 3; funext k
  by_cases hk : k ∈ Bal
  · simp only [bd, indicator_of_mem hk, sq]
  · simp only [bd, indicator_of_notMem hk, mul_zero]
end vec

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {a b : smAlg Ω}
/-- `B, J, Z` for smooth bounded fields -/
noncomputable def VB (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω) : Fin 3 → Lp ℂ 2 P := ![cl P (a * a), cl P (b * b), ((2 : ℝ) : ℂ) • cl P (a * b)]
noncomputable def VJ (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω) : Lp ℂ 2 P := (I / 2) • cl P ((fieldTr P).jj a b)
noncomputable def VZ (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (χ₀ : ℝ → ℝ) (a b : smAlg Ω) (n : ℕ) : Fin 2 → Lp ℂ 2 P :=
  ![mult (R2 P) χ₀ (cl P ((fieldTr P).zm 1 false (n / 2) a a)), mult (R2 P) χ₀ (cl P ((fieldTr P).zm (1 / rr) false (n / 2) b b))]

lemma kf_sum' {c : List Z3} (h : c.length ≤ 24) {M : ℕ} (hM : (Raw.kap c).length ≤ M) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range M, Raw.kf c m * f m = ∑ m ∈ Finset.range 12, if m = 0 then 0 else -2 * ZP.gf c (2 * m) * f m := by
  have h1 := (ZP.fsum_range (fun m => (Polynomial.C (f m) : Polynomial ℝ)) (Raw.kap c) hM).symm.trans (ZP.fsum_range (fun m => (Polynomial.C (f m) : Polynomial ℝ)) (Raw.kap c) (N := 12) (by rw [kap_len, evs_len]; omega))
  have h2 := congrArg (Polynomial.eval 0) h1
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at h2
  refine h2.trans (Finset.sum_congr rfl fun m _ => ?_)
  split_ifs with h0
  · subst h0; have := Raw.kf_zero c; rw [Raw.kf] at this; rw [this, zero_mul]
  · rw [← Raw.kf_eq c m h0]; rfl

lemma con_ab' (n : Near2 a b) : (R2 P).Con (cl P (a * b)) Bal := (con_ab n.pa n.pb).mono Ss_bal
lemma con_jj (n : Near2 a b) : (R2 P).Con (cl P ((fieldTr P).jj a b)) Bal := (con_act mSs (fun f g => con_ab) n.pa n.pb _).mono Ss_bal

variable {R : Raw} {bt gm : Z3} (v : R.Valid) (v2 : R.Valid2 bt gm)
include v v2
lemma dl_eval (τ : ℝ) : (R.L : ℝ) * (ofRaw R bt gm).δ.eval τ = (ZP.P R.dl).eval τ := by
  have hL := (Raw.mkCert v).hL
  have h : (ofRaw R bt gm).δ = Polynomial.C (1 / (R.L : ℝ)) * ZP.P R.dl := by
    rw [Data.δ, dl_eq v v2, mul_div_cancel_left₀]
    exact mul_ne_zero (Polynomial.C_ne_zero.2 two_ne_zero) Data.w_ne
  rw [h, Polynomial.eval_mul, Polynomial.eval_C]; field_simp

theorem Q4_end {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) (n : Near2 a b) :
    (R.L : ℝ) * Q4V (R2 P) (ofRaw R bt gm) χ₀ (VB P a b) (VJ P a b) (VZ P χ₀ a b) = ((Raw.mkCert v).Q4 (fieldTr P) a b).re
      + ((Lam P (Raw.mkCert v).k1 (Raw.mkCert v).M (Raw.mkCert v).κ1 1 1 (fun τ => χ₀ τ ^ 2) a a - Lam P (Raw.mkCert v).k1 (Raw.mkCert v).M (Raw.mkCert v).κ1 1 1 (fun τ => (Raw.mkCert v).c.eval τ ^ 2) a a)
        + (Lam P (Raw.mkCert v).kq (Raw.mkCert v).M (Raw.mkCert v).κq (1 / rr) (1 / rr) (fun τ => χ₀ τ ^ 2) b b - Lam P (Raw.mkCert v).kq (Raw.mkCert v).M (Raw.mkCert v).κq (1 / rr) (1 / rr) (fun τ => (Raw.mkCert v).c.eval τ ^ 2) b b)
        + 2 * (Lam P (Raw.mkCert v).km (Raw.mkCert v).M (Raw.mkCert v).κm 1 (1 / rr) (fun τ => χ₀ τ ^ 2) a b - Lam P (Raw.mkCert v).km (Raw.mkCert v).M (Raw.mkCert v).κm 1 (1 / rr) (fun τ => (Raw.mkCert v).c.eval τ ^ 2) a b)) := by
  set D := ofRaw R bt gm with hD
  set Ce := Raw.mkCert v with hCe
  have hL' : (R.L : ℝ) ≠ 0 := Ce.hL.ne'
  have lP : ∀ F : Polynomial ℝ, Lb fun τ => F.eval τ := fun F => Lb.of_cont F.continuous
  have l2 : Lb fun τ => χ₀ τ ^ 2 := by simpa only [sq] using hχ.lb.mul hχ.lb
  have caa : (R2 P).Con (cl P (a * a)) Bal := con_same n false
  have cbb : (R2 P).Con (cl P (b * b)) Bal := con_same n true
  have cab : (R2 P).Con (cl P (a * b)) Bal := con_ab' n
  have caz : ∀ s e m, (R2 P).Con (cl P ((fieldTr P).zm s e m a a)) Bal := fun s e m => con_act_same n false _
  have cbz : ∀ s e m, (R2 P).Con (cl P ((fieldTr P).zm s e m b b)) Bal := fun s e m => con_act_same n true _
  -- values of the matrices
  have g00 : ∀ τ, (R.L : ℝ) * D.G τ 0 0 = Ce.p1.eval τ := fun τ => by
    change (R.L : ℝ) * D.g11.eval τ = (ZP.P R.g1).eval τ
    rw [hD, g11_eq v v2, Polynomial.eval_mul, Polynomial.eval_C]; field_simp
  have g11 : ∀ τ, (R.L : ℝ) * D.G τ 1 1 = Ce.pq.eval τ := fun τ => by
    change (R.L : ℝ) * D.gqq.eval τ = (ZP.P R.gq).eval τ
    rw [hD, gqq_eq v v2, Polynomial.eval_mul, Polynomial.eval_C]; field_simp
  have g22 : ∀ τ, (R.L : ℝ) * D.G τ 2 2 = Ce.pS.eval τ := fun τ => by
    change (R.L : ℝ) * (1 / 2 * (D.g1q.eval τ + (Polynomial.C (1 / (R.L : ℝ)) * ZP.P R.hD).eval τ)) = (ZP.P R.gS).eval τ
    rw [hD, g1q_eq v v2]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_ofNat]; field_simp; ring
  have g01 : ∀ τ, (R.L : ℝ) * D.G τ 0 1 = Ce.pC.eval τ := fun τ => by
    change (R.L : ℝ) * (Polynomial.C (1 / (R.L : ℝ)) * ZP.P R.hC).eval τ = (ZP.P R.hC).eval τ
    rw [Polynomial.eval_mul, Polynomial.eval_C]; field_simp
  have g02 : ∀ τ, (R.L : ℝ) * D.G τ 0 2 = Ce.pA.eval τ := fun τ => by
    change (R.L : ℝ) * (Polynomial.C (1 / (R.L : ℝ)) * ZP.P R.hA).eval τ = (ZP.P R.hA).eval τ
    rw [Polynomial.eval_mul, Polynomial.eval_C]; field_simp
  have g12 : ∀ τ, (R.L : ℝ) * D.G τ 1 2 = Ce.pB.eval τ := fun τ => by
    change (R.L : ℝ) * (Polynomial.C (1 / (R.L : ℝ)) * ZP.P R.hB).eval τ = (ZP.P R.hB).eval τ
    rw [Polynomial.eval_mul, Polynomial.eval_C]; field_simp
  have kk := K_eq v v2
  have k00 : ∀ τ, (R.L : ℝ) * D.K3 τ 0 0 = Ce.k1.eval τ := fun τ => by
    change (R.L : ℝ) * D.K τ 0 0 = ZP.pv R.k1 τ; rw [hD, (kk τ).1]; field_simp
  have k01 : ∀ τ, (R.L : ℝ) * D.K3 τ 0 1 = Ce.km.eval τ := fun τ => by
    change (R.L : ℝ) * D.K τ 0 1 = ZP.pv R.km τ; rw [hD, (kk τ).2.1]; field_simp
  have k11 : ∀ τ, (R.L : ℝ) * D.K3 τ 1 1 = Ce.kq.eval τ := fun τ => by
    change (R.L : ℝ) * D.K τ 1 1 = ZP.pv R.kq τ; rw [hD, (kk τ).2.2.2]; field_simp
  have k02 : ∀ τ, D.K3 τ 0 2 = 0 := fun τ => rfl
  have k12 : ∀ τ, D.K3 τ 1 2 = 0 := fun τ => rfl
  have k22 : ∀ τ, D.K3 τ 2 2 = 0 := fun τ => rfl
  have gtv : ∀ τ i j, Gt D χ₀ τ i j = D.G τ i j - χ₀ τ ^ 2 * D.K3 τ i j := fun τ i j => rfl
  have lG : ∀ i j, Lb fun τ => Gt D χ₀ τ i j := lb_Gt hχ
  -- the entries
  have t1 : ∀ (i j : Fin 3) (p k : Polynomial ℝ), (∀ τ, (R.L : ℝ) * D.G τ i j = p.eval τ) → (∀ τ, (R.L : ℝ) * D.K3 τ i j = k.eval τ) → ∀ (f : Lp ℂ 2 P) {g : Lp ℂ 2 P}, (R2 P).Con g Bal →
      (R.L : ℝ) * fm (R2 P) (fun τ => Gt D χ₀ τ i j) f g = fm (R2 P) (fun τ => p.eval τ) f g - fm (R2 P) (fun τ => χ₀ τ ^ 2 * k.eval τ) f g := fun i j p k h1 h2 f g hg =>
    fm_comb (lG i j) (lP p) (l2.mul (lP k)) (fun τ _ => by rw [gtv, mul_sub, h1, mul_left_comm, h2]) f hg
  have t2 : ∀ (i j : Fin 3) (p : Polynomial ℝ), (∀ τ, (R.L : ℝ) * D.G τ i j = p.eval τ) → (∀ τ, D.K3 τ i j = 0) → ∀ (f : Lp ℂ 2 P) {g : Lp ℂ 2 P}, (R2 P).Con g Bal →
      (R.L : ℝ) * fm (R2 P) (fun τ => Gt D χ₀ τ i j) f g = fm (R2 P) (fun τ => p.eval τ) f g := fun i j p h1 h2 f g hg =>
    fm_scale (lG i j) (lP p) (fun τ _ => by rw [gtv, h2, mul_zero, sub_zero, h1]) f hg
  have sy : ∀ i j, (fun τ => Gt D χ₀ τ i j) = fun τ => Gt D χ₀ τ j i := fun i j => funext fun τ => Gt_symm τ i j
  -- first sum
  have s1 : (R.L : ℝ) * ∑ i, ∑ j, (⟪VB P a b i, mult (R2 P) (fun τ => Gt D χ₀ τ i j) (VB P a b j)⟫_ℂ).re
      = (fm (R2 P) (fun τ => Ce.p1.eval τ) (cl P (a * a)) (cl P (a * a)) - fm (R2 P) (fun τ => χ₀ τ ^ 2 * Ce.k1.eval τ) (cl P (a * a)) (cl P (a * a)))
        + (fm (R2 P) (fun τ => Ce.pq.eval τ) (cl P (b * b)) (cl P (b * b)) - fm (R2 P) (fun τ => χ₀ τ ^ 2 * Ce.kq.eval τ) (cl P (b * b)) (cl P (b * b)))
        + 2 * (fm (R2 P) (fun τ => Ce.pC.eval τ) (cl P (a * a)) (cl P (b * b)) - fm (R2 P) (fun τ => χ₀ τ ^ 2 * Ce.km.eval τ) (cl P (a * a)) (cl P (b * b)))
        + 4 * fm (R2 P) (fun τ => Ce.pA.eval τ) (cl P (a * a)) (cl P (a * b)) + 4 * fm (R2 P) (fun τ => Ce.pB.eval τ) (cl P (b * b)) (cl P (a * b)) + 4 * fm (R2 P) (fun τ => Ce.pS.eval τ) (cl P (a * b)) (cl P (a * b)) := by
    have v0 : VB P a b 0 = cl P (a * a) := rfl
    have v1 : VB P a b 1 = cl P (b * b) := rfl
    have v2' : VB P a b 2 = ((2 : ℝ) : ℂ) • cl P (a * b) := rfl
    change (R.L : ℝ) * ∑ i, ∑ j, fm (R2 P) (fun τ => Gt D χ₀ τ i j) (VB P a b i) (VB P a b j) = _
    simp only [Fin.sum_univ_three, v0, v1, v2']
    rw [sy 1 0, sy 2 0, sy 2 1, fm_symm (lG 0 1) cbb caa, fm_smul_left, fm_smul_left, fm_smul_left, fm_smul_right (lG 0 2) _ _ cab, fm_smul_right (lG 1 2) _ _ cab, fm_smul_right (lG 2 2) _ _ cab,
      fm_symm (lG 0 2) cab caa, fm_symm (lG 1 2) cab cbb]
    rw [← t1 0 0 Ce.p1 Ce.k1 g00 k00 _ caa, ← t1 1 1 Ce.pq Ce.kq g11 k11 _ cbb, ← t1 0 1 Ce.pC Ce.km g01 k01 _ cbb, ← t2 0 2 Ce.pA g02 k02 _ cab, ← t2 1 2 Ce.pB g12 k12 _ cab, ← t2 2 2 Ce.pS g22 k22 _ cab]
    ring
  -- the current
  have s2 : (R.L : ℝ) * (4 * (⟪VJ P a b, mult (R2 P) (fun τ => D.δ.eval τ) (VJ P a b)⟫_ℂ).re) = (-(fieldTr P).bl Ce.pδ ((fieldTr P).jj a b) ((fieldTr P).jj a b)).re := by
    have hj : cj ((fieldTr P).jj a b) = (-1 : ℂ) • (fieldTr P).jj a b := by rw [cj_jj, n.ra, n.rb]
    have e1 : (⟪VJ P a b, mult (R2 P) (fun τ => D.δ.eval τ) (VJ P a b)⟫_ℂ) = 1 / 4 * ⟪cl P ((fieldTr P).jj a b), mult (R2 P) (fun τ => D.δ.eval τ) (cl P ((fieldTr P).jj a b))⟫_ℂ := by
      rw [VJ, mult_bd (lP D.δ) ((con_jj n).smul mBal _) subset_rfl, (R2 P).rs_vsmul (lP D.δ).bmr, inner_smul_left, inner_smul_right, mult_bd (lP D.δ) (con_jj n) subset_rfl, ← mul_assoc]
      congr 1
      simp only [map_div₀, conj_I, map_ofNat]
      linear_combination (-1 / 4) * I_sq
    have e2 := fm_scale (R := R2 P) (c := (R.L : ℝ)) (lP D.δ) (lP Ce.pδ) (fun τ _ => dl_eval v v2 τ) (cl P ((fieldTr P).jj a b)) (con_jj n)
    rw [bl_mult, hj, map_smul, inner_smul_left, e1]
    simp only [map_neg, map_one, neg_one_mul, neg_neg]
    change _ = fm (R2 P) (fun τ => Ce.pδ.eval τ) (cl P ((fieldTr P).jj a b)) (cl P ((fieldTr P).jj a b))
    rw [← e2, fm]
    have : ∀ z : ℂ, (1 / 4 * z).re = 1 / 4 * z.re := fun z => by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
    rw [this]; ring
  -- the terms `Z`
  have hlen := v2.len
  have hK := v.K
  simp only [Raw.ckK, Bool.and_eq_true, decide_eq_true_eq] at hlen hK
  have s3 : ∀ (i j : Fin 2) (c : List Z3), c.length ≤ 24 → (Raw.kap c).length ≤ R.M → (∀ m, (R.L : ℝ) * D.Kn m i j = -2 * ZP.gf c m) → ∀ g : ℕ → ℝ,
      (R.L : ℝ) * ∑ n ∈ D.evn, D.Kn n i j * g (n / 2) = ∑ m ∈ Finset.range R.M, Raw.kf c m * g m := fun i j c h1 h2 h3 g => by
    rw [kf_sum' h1 h2, hD, evn_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h0
    · rw [mul_zero]
    · rw [Nat.mul_div_cancel_left m two_pos, ← mul_assoc, h3]
  have kn0 : ∀ m, (R.L : ℝ) * D.Kn m 0 0 = -2 * ZP.gf R.c1 m := fun m => by change (R.L : ℝ) * (-2 * (ZP.gf R.c1 m / R.L)) = _; field_simp
  have kn1 : ∀ m, (R.L : ℝ) * D.Kn m 1 1 = -2 * ZP.gf R.cq m := fun m => by change (R.L : ℝ) * (-2 * (ZP.gf R.cq m / R.L)) = _; field_simp
  have knm : ∀ m, (R.L : ℝ) * D.Kn m 0 1 = -2 * ZP.gf R.cm m := fun m => by change (R.L : ℝ) * (-2 * (ZP.gf R.cm m / R.L)) = _; field_simp
  have s4 : (R.L : ℝ) * ∑ n ∈ D.evn, ∑ i, ∑ j, D.Kn n i j * (⟪VZ P χ₀ a b n i, VZ P χ₀ a b n j⟫_ℂ).re
      = ∑ m ∈ Finset.range Ce.M, Ce.κ1 m * fm (R2 P) (fun τ => χ₀ τ ^ 2) (cl P ((fieldTr P).zm 1 false m a a)) (cl P ((fieldTr P).zm 1 false m a a))
        + ∑ m ∈ Finset.range Ce.M, Ce.κq m * fm (R2 P) (fun τ => χ₀ τ ^ 2) (cl P ((fieldTr P).zm (1 / rr) false m b b)) (cl P ((fieldTr P).zm (1 / rr) false m b b))
        + 2 * ∑ m ∈ Finset.range Ce.M, Ce.κm m * fm (R2 P) (fun τ => χ₀ τ ^ 2) (cl P ((fieldTr P).zm 1 false m a a)) (cl P ((fieldTr P).zm (1 / rr) false m b b)) := by
    have r1 := s3 0 0 R.c1 hlen.1.1 hK.1.1.2 kn0 fun m => fm (R2 P) (fun τ => χ₀ τ ^ 2) (cl P ((fieldTr P).zm 1 false m a a)) (cl P ((fieldTr P).zm 1 false m a a))
    have r2 := s3 1 1 R.cq hlen.1.2 hK.1.2 kn1 fun m => fm (R2 P) (fun τ => χ₀ τ ^ 2) (cl P ((fieldTr P).zm (1 / rr) false m b b)) (cl P ((fieldTr P).zm (1 / rr) false m b b))
    have r3 := s3 0 1 R.cm hlen.2 hK.2 knm fun m => fm (R2 P) (fun τ => χ₀ τ ^ 2) (cl P ((fieldTr P).zm 1 false m a a)) (cl P ((fieldTr P).zm (1 / rr) false m b b))
    change _ = ∑ m ∈ Finset.range R.M, Raw.kf R.c1 m * _ + ∑ m ∈ Finset.range R.M, Raw.kf R.cq m * _ + 2 * ∑ m ∈ Finset.range R.M, Raw.kf R.cm m * _
    have ks : ∀ m, D.Kn m 1 0 = D.Kn m 0 1 := fun m => rfl
    have body : ∀ m, ∑ i, ∑ j, D.Kn m i j * (⟪VZ P χ₀ a b m i, VZ P χ₀ a b m j⟫_ℂ).re
        = D.Kn m 0 0 * fm (R2 P) (fun τ => χ₀ τ ^ 2) (cl P ((fieldTr P).zm 1 false (m / 2) a a)) (cl P ((fieldTr P).zm 1 false (m / 2) a a))
          + D.Kn m 1 1 * fm (R2 P) (fun τ => χ₀ τ ^ 2) (cl P ((fieldTr P).zm (1 / rr) false (m / 2) b b)) (cl P ((fieldTr P).zm (1 / rr) false (m / 2) b b))
          + 2 * (D.Kn m 0 1 * fm (R2 P) (fun τ => χ₀ τ ^ 2) (cl P ((fieldTr P).zm 1 false (m / 2) a a)) (cl P ((fieldTr P).zm (1 / rr) false (m / 2) b b))) := fun m => by
      have z0 : VZ P χ₀ a b m 0 = mult (R2 P) χ₀ (cl P ((fieldTr P).zm 1 false (m / 2) a a)) := rfl
      have z1 : VZ P χ₀ a b m 1 = mult (R2 P) χ₀ (cl P ((fieldTr P).zm (1 / rr) false (m / 2) b b)) := rfl
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, z0, z1, ks]
      rw [fm_sq hχ.lb (caz _ _ _) (caz _ _ _), fm_sq hχ.lb (caz _ _ _) (cbz _ _ _), fm_sq hχ.lb (cbz _ _ _) (caz _ _ _), fm_sq hχ.lb (cbz _ _ _) (cbz _ _ _), fm_symm l2 (cbz _ _ _) (caz _ _ _)]
      ring
    rw [← r1, ← r2, ← r3, Finset.sum_congr rfl fun m _ => body m, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- the certificate
  have p1 := Lam_poly (P := P) n Ce.p1 Ce.k1 Ce.c Ce.M Ce.κ1 1 1 false false
  have p2 := Lam_poly (P := P) n Ce.pq Ce.kq Ce.c Ce.M Ce.κq (1 / rr) (1 / rr) true true
  have p3 := Lam_poly (P := P) n Ce.pC Ce.km Ce.c Ce.M Ce.κm 1 (1 / rr) false true
  simp only [cond_true, cond_false, sub_re] at p1 p2 p3
  have raa : cj (a * a) = a * a := by rw [cj_mul, n.ra]
  have rbb : cj (b * b) = b * b := by rw [cj_mul, n.rb]
  have rab : cj (a * b) = a * b := by rw [cj_mul, n.ra, n.rb]
  have bf : ∀ (F : Polynomial ℝ) (x y : smAlg Ω), cj y = y → (R2 P).Con (cl P x) Bal → (R2 P).Con (cl P y) Bal → ((fieldTr P).bl F x y).re = fm (R2 P) (fun τ => F.eval τ) (cl P x) (cl P y) := fun F x y hy hx hy' => by
    rw [bl_mult, hy]; exact mult_symm_re (lP F) hy' hx
  rw [bf _ _ _ raa caa caa] at p1
  rw [bf _ _ _ rbb cbb cbb] at p2
  rw [bf _ _ _ rbb caa cbb] at p3
  have h2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  have h4 : ∀ z : ℂ, (4 * z).re = 4 * z.re := fun z => by simp
  have q4 : (Ce.Q4 (fieldTr P) a b).re = ((fieldTr P).BF Ce.p1 Ce.k1 Ce.c Ce.M Ce.κ1 1 1 a a a a).re + ((fieldTr P).BF Ce.pq Ce.kq Ce.c Ce.M Ce.κq (1 / rr) (1 / rr) b b b b).re
      + 2 * ((fieldTr P).BF Ce.pC Ce.km Ce.c Ce.M Ce.κm 1 (1 / rr) a a b b).re + 4 * fm (R2 P) (fun τ => Ce.pA.eval τ) (cl P (a * a)) (cl P (a * b)) + 4 * fm (R2 P) (fun τ => Ce.pB.eval τ) (cl P (b * b)) (cl P (a * b))
      + 4 * fm (R2 P) (fun τ => Ce.pS.eval τ) (cl P (a * b)) (cl P (a * b)) + (-(fieldTr P).bl Ce.pδ ((fieldTr P).jj a b) ((fieldTr P).jj a b)).re := by
    rw [Cert.Q4, sub_eq_add_neg, mul_comm b a]
    simp only [add_re, h2, h4]
    rw [bf _ _ _ rab caa cab, bf _ _ _ rab cbb cab, bf _ _ _ rab cab cab]
  have l : ∀ (k : Polynomial ℝ) (M : ℕ) (κ : ℕ → ℝ) (s s' : ℝ) (u w : smAlg Ω), Lam P k M κ s s' (fun τ => χ₀ τ ^ 2) u w = -fm (R2 P) (fun τ => χ₀ τ ^ 2 * k.eval τ) (cl P (u * u)) (cl P (w * w))
      + ∑ m ∈ Finset.range M, κ m * fm (R2 P) (fun τ => χ₀ τ ^ 2) (cl P ((fieldTr P).zm s false m u u)) (cl P ((fieldTr P).zm s' false m w w)) := fun k M κ s s' u w => rfl
  rw [Q4V, mul_add, mul_add, s1, s2, s4, q4, ← p1, ← p2, ← p3, l, l, l]
  ring
end
end P81
end Dodecagonal
