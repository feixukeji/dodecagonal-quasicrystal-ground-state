import Dodecagonal.BddSplit

/-! # Theorem 9.4 with the sum of squares `Σ_t` of Theorem 8.1 and any radial cut-off `χ` -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped SchwartzMap InnerProductSpace ENNReal
open P81

section
variable {Ω : Type u} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {φ : Ω → ℝ} {M : ℝ}

lemma con_rsS {G : Lp ℂ 2 P} {a : ℂ → ℝ} (ha : Bmr a) {s : Set ℂ} (h : ∀ k, a k ≠ 0 → k ∈ s) : (R2 P).Con ((R2 P).rs G a) s := by
  rw [Rep.Con, rs, (R2 P).spec_sp (ha.bmu.memLp _), ae_withDensity_iff ((ha.bmu.1.norm.pow_const 2).ennreal_ofReal)]
  refine Eventually.of_forall fun k hk => h k fun h0 => hk ?_
  rw [h0]; simp

variable {η : ℝ} {χ : ℂ → ℝ} (c : ShellCut η χ) (hη : η ≤ 1 / 1000000) (h1 : Measurable φ) (h2 : ∀ ω, |φ ω| ≤ M)

/-- the two components of `u = χ(D) φ`, as averages of `φ` -/
noncomputable def uS1 : smAlg Ω := cvs c.c1.kr (bmc h1 h2)
noncomputable def uSq : smAlg Ω := cvs c.cq.kr (bmc h1 h2)
/-- `u = χ(D) φ` as a function -/
noncomputable def uSR : Ω → ℝ := reS (uS1 c h1 h2 + uSq c h1 h2)
/-- the bound for `u` -/
noncomputable def ShellCut.K (c : ShellCut η χ) : ℝ := (∫ y, ‖c.c1.kr y‖) + ∫ y, ‖c.cq.kr y‖
lemma ShellCut.K_nonneg (c : ShellCut η χ) : 0 ≤ c.K := add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

lemma cl_v1 : cl P (uS1 c h1 h2) = (R2 P).rs (gc P h1 h2) (ShellCut.p1 χ) := cl_cut c.c1 (bmc h1 h2) (gc_ae h1 h2)
lemma cl_vq : cl P (uSq c h1 h2) = (R2 P).rs (gc P h1 h2) (ShellCut.pq χ) := cl_cut c.cq (bmc h1 h2) (gc_ae h1 h2)
include hη in
lemma cl_v : cl P (uS1 c h1 h2 + uSq c h1 h2) = (R2 P).rs (gc P h1 h2) χ := by
  rw [map_add, cl_v1, cl_vq, ← (R2 P).rs_add c.bmr1 c.bmrq]; congr 1; funext k; exact c.sum hη k
include hη in
lemma cl_vh : gc P h1 h2 - cl P (uS1 c h1 h2 + uSq c h1 h2) = (R2 P).rs (gc P h1 h2) fun k => 1 - χ k := by
  rw [cl_v c hη h1 h2]
  conv_lhs => enter [1]; rw [← Rep.rs_one (R := R2 P) (gc P h1 h2)]
  have := (R2 P).rs_add (f := gc P h1 h2) (a := fun k => 1 - χ k) (b := χ) c.bmr' c.bmr
  simp only [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]
lemma v_cj : cj (uS1 c h1 h2 + uSq c h1 h2) = uS1 c h1 h2 + uSq c h1 h2 := by
  rw [cj_add, uS1, uSq, cvs_real c.kr_real1 _ fun ω => conj_ofReal _, cvs_real c.kr_realq _ fun ω => conj_ofReal _]
lemma vR_eq (ω : Ω) : (uS1 c h1 h2 + uSq c h1 h2 : smAlg Ω).1 ω = (uSR c h1 h2 ω : ℂ) := reS_eq (v_cj c h1 h2) ω
lemma vR_meas : Measurable (uSR c h1 h2) := reS_meas _
lemma vR_le (ω : Ω) : |uSR c h1 h2 ω| ≤ M * c.K := by
  have k3 : |uSR c h1 h2 ω| ≤ ‖(uS1 c h1 h2).1 ω + (uSq c h1 h2).1 ω‖ := reS_le (uS1 c h1 h2 + uSq c h1 h2) ω
  have k1 := cv_norm_le c.c1.kr (bmc h1 h2) ω
  have k2 := cv_norm_le c.cq.kr (bmc h1 h2) ω
  refine k3.trans ((norm_add_le _ _).trans ((add_le_add k1 k2).trans_eq ?_))
  rw [ShellCut.K]; ring
lemma vR_mem : MemLp (uSR c h1 h2) 4 P := bmem (vR_meas c h1 h2) (vR_le c h1 h2)
lemma vh_le (ω : Ω) : |φ ω - uSR c h1 h2 ω| ≤ M + M * c.K := (abs_sub _ _).trans (add_le_add (h2 ω) (vR_le c h1 h2 ω))
lemma incl_vR : incl P (toL4 (vR_mem c h1 h2)) = cl P (uS1 c h1 h2 + uSq c h1 h2) := Lp.ext (by
  filter_upwards [incl_coe (toL4 (vR_mem (P := P) c h1 h2)), toL4_coe (vR_mem (P := P) c h1 h2), cl_coe (P := P) (uS1 c h1 h2 + uSq c h1 h2)] with ω e1 e2 e3
  rw [e1, e2, e3, vR_eq])
lemma vh_ae : (gc P h1 h2 - cl P (uS1 c h1 h2 + uSq c h1 h2) : Lp ℂ 2 P) =ᵐ[P] fun ω => ((φ ω - uSR c h1 h2 ω : ℝ) : ℂ) := by
  filter_upwards [Lp.coeFn_sub (gc P h1 h2) (cl P (uS1 c h1 h2 + uSq c h1 h2)), gc_ae (P := P) h1 h2, cl_coe (P := P) (uS1 c h1 h2 + uSq c h1 h2)] with ω e1 e2 e3
  rw [e1, Pi.sub_apply, e2, e3, vR_eq, ofReal_sub]

include hη in
lemma v2_le : ∫ ω, uSR c h1 h2 ω ^ 2 ∂P ≤ ‖gc P h1 h2‖ ^ 2 := by
  rw [← m2_eq (vR_mem c h1 h2), incl_vR, cl_v c hη]
  exact pow_le_pow_left₀ (norm_nonneg _) (rs_norm_le c.bmr c.abs1 _) 2
lemma vh2 : ∫ ω, (φ ω - uSR c h1 h2 ω) ^ 2 ∂P = ‖gc P h1 h2 - cl P (uS1 c h1 h2 + uSq c h1 h2)‖ ^ 2 := by
  rw [l2_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [vh_ae (P := P) c h1 h2] with ω h
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
include hη in
lemma vh_nonneg : 0 ≤ ∫ ω, uSR c h1 h2 ω * (φ ω - uSR c h1 h2 ω) ∂P := by
  have e : ((∫ ω, uSR c h1 h2 ω * (φ ω - uSR c h1 h2 ω) ∂P : ℝ) : ℂ) = ⟪cl P (uS1 c h1 h2 + uSq c h1 h2), gc P h1 h2 - cl P (uS1 c h1 h2 + uSq c h1 h2)⟫_ℂ := by
    rw [inner2, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [cl_coe (P := P) (uS1 c h1 h2 + uSq c h1 h2), vh_ae (P := P) c h1 h2] with ω e1 e2
    rw [e1, e2, vR_eq, conj_ofReal, ofReal_mul]
  have e2 : ⟪cl P (uS1 c h1 h2 + uSq c h1 h2), gc P h1 h2 - cl P (uS1 c h1 h2 + uSq c h1 h2)⟫_ℂ = ((∫ k, χ k * (1 - χ k) ∂((R2 P).spec (gc P h1 h2)) : ℝ) : ℂ) := by
    rw [cl_vh c hη, cl_v c hη, rs, rs, (R2 P).inner_sp (c.bmr.bmu.memLp _) (c.bmr'.bmu.memLp _), ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [conj_ofReal, ofReal_mul]
  rw [e2, ofReal_inj] at e
  rw [e]
  exact integral_nonneg fun k => mul_nonneg (c.nonneg k) (by linarith [c.le_one k])

/-! ### elastic energies -/
include hη in
lemma el_v (hE : elast P φ ≠ ∞) : elast P (uSR c h1 h2) = ENNReal.ofReal (∫ k, χ k ^ 2 * Wsym k ∂(spm P φ)) := by
  have hi := mulW_int hE c.meas c.abs1
  have e : ((R2 P).rs (gc P h1 h2) χ : Lp ℂ 2 P) =ᵐ[P] fun ω => (uSR c h1 h2 ω : ℂ) := by
    rw [← cl_v c hη h1 h2]
    exact (cl_coe _).trans (Eventually.of_forall fun ω => vR_eq c h1 h2 ω)
  rw [← gc_spec (P := P) h1 h2] at hi
  rw [rs_elast (vR_mem c h1 h2) c.bmr e hi, gc_spec]
include hη in
lemma el_h (hE : elast P φ ≠ ∞) : elast P (fun ω => φ ω - uSR c h1 h2 ω) = ENNReal.ofReal (∫ k, (1 - χ k) ^ 2 * Wsym k ∂(spm P φ)) := by
  have hi := mulW_int hE c.bmr'.1 c.abs1'
  have e : ((R2 P).rs (gc P h1 h2) (fun k => 1 - χ k) : Lp ℂ 2 P) =ᵐ[P] fun ω => ((φ ω - uSR c h1 h2 ω : ℝ) : ℂ) := by
    rw [← cl_vh c hη h1 h2]; exact vh_ae c h1 h2
  rw [← gc_spec (P := P) h1 h2] at hi
  have hm : MemLp (fun ω => φ ω - uSR c h1 h2 ω) 4 P := bmem (h1.sub (vR_meas c h1 h2)) (vh_le c h1 h2)
  rw [rs_elast hm c.bmr' e hi, gc_spec]
include c in
lemma el_split (hE : elast P φ ≠ ∞) : (∫ k, χ k ^ 2 * Wsym k ∂(spm P φ)) + ∫ k, (1 - χ k) ^ 2 * Wsym k ∂(spm P φ) ≤ (elast P φ).toReal := by
  rw [(W_int hE).2, ← integral_add (mulW_int hE c.meas c.abs1) (mulW_int hE c.bmr'.1 c.abs1')]
  exact integral_mono ((mulW_int hE c.meas c.abs1).add (mulW_int hE c.bmr'.1 c.abs1')) (W_int hE).1 c.W_split
include hη in
lemma vh2_le (hE : elast P φ ≠ ∞) {w : ℝ} (hw : ∀ k, (1 - χ k) ^ 2 ≤ w * ((1 - χ k) ^ 2 * Wsym k)) :
    ∫ ω, (φ ω - uSR c h1 h2 ω) ^ 2 ∂P ≤ w * ∫ k, (1 - χ k) ^ 2 * Wsym k ∂(spm P φ) := by
  rw [vh2, cl_vh c hη, rs_nsq c.bmr', gc_spec, ← integral_const_mul]
  exact integral_mono (bmr_sq c.bmr' _) ((mulW_int hE c.bmr'.1 c.abs1').const_mul _) hw

/-! ### the components of `u/t` in `L⁴` -/
variable (P) in
noncomputable def uT1 (t : ℝ) : Lp ℂ 4 P := ((t⁻¹ : ℝ) : ℂ) • oP P c.c1.kr (toL4 (bmem h1 h2))
variable (P) in
noncomputable def uTq (t : ℝ) : Lp ℂ 4 P := ((t⁻¹ : ℝ) : ℂ) • oP P c.cq.kr (toL4 (bmem h1 h2))
lemma ls_smul {A : Lp ℂ 4 P} {a : smAlg Ω} (h : LS A a) (s : ℂ) : LS (s • A) (s • a) := by
  have := h.comb h s 0
  rwa [zero_smul, zero_smul, add_zero, add_zero] at this
lemma ls_w1 (t : ℝ) : LS (uT1 P c h1 h2 t) (((t⁻¹ : ℝ) : ℂ) • uS1 c h1 h2) := ls_smul (ls_oP _ (bmc h1 h2) (toL4_coe _)) _
lemma ls_wq (t : ℝ) : LS (uTq P c h1 h2 t) (((t⁻¹ : ℝ) : ℂ) • uSq c h1 h2) := ls_smul (ls_oP _ (bmc h1 h2) (toL4_coe _)) _

include hη in
lemma near_uT (t : ℝ) : NearShell P η (toL4 ((vR_mem (P := P) c h1 h2).const_mul t⁻¹)) (uT1 P c h1 h2 t) (uTq P c h1 h2 t) := by
  refine ⟨toL4_real _, incl_injective ?_, ?_, ?_⟩
  · rw [map_add, (ls_w1 c h1 h2 t).incl, (ls_wq c h1 h2 t).incl, ← map_add, ← smul_add]
    refine Lp.ext ?_
    filter_upwards [incl_coe (toL4 ((vR_mem (P := P) c h1 h2).const_mul t⁻¹)), toL4_coe ((vR_mem (P := P) c h1 h2).const_mul t⁻¹), cl_coe (P := P) (((t⁻¹ : ℝ) : ℂ) • (uS1 c h1 h2 + uSq c h1 h2))] with ω e1 e2 e3
    rw [e1, e2, e3]
    change _ = ((t⁻¹ : ℝ) : ℂ) * (uS1 c h1 h2 + uSq c h1 h2 : smAlg Ω).1 ω
    rw [vR_eq, ofReal_mul]
  · rw [(ls_w1 c h1 h2 t).incl, map_smul, cl_v1]
    exact (con_rsS c.bmr1 fun k hk => c.mem1 hη hk).smul (mAsh _ _) _
  · rw [(ls_wq c h1 h2 t).incl, map_smul, cl_vq]
    exact (con_rsS c.bmrq fun k hk => c.memq hη hk).smul (mAsh _ _) _

include hη in
lemma rho_le (hE : elast P φ ≠ ∞) {t : ℝ} (ht : 0 < t) : rhoD P (uT1 P c h1 h2 t) (uTq P c h1 h2 t) ≤ t⁻¹ * √(∫ k, χ k ^ 2 * Wsym k ∂(spm P φ)) := by
  have hi := mulW_int hE c.meas c.abs1
  have ti := inv_pos.2 ht
  have key : ∀ (ρ : ℝ) {v : smAlg Ω} {m : ℂ → ℝ} (hm : Bmr m) (_ : cl P v = (R2 P).rs (gc P h1 h2) m),
      Integrable (fun k => m k ^ 2 * (‖k‖ ^ 2 - ρ) ^ 2) (spm P φ) ∧ ‖cl P (shellOp P ρ (((t⁻¹ : ℝ) : ℂ) • v))‖ ^ 2 = t⁻¹ ^ 2 * ∫ k, m k ^ 2 * (‖k‖ ^ 2 - ρ) ^ 2 ∂(spm P φ) := by
    intro ρ v m hm e
    obtain ⟨i1, i2⟩ := nsq_op (P := P) (hm.bmu.memLp _) e (Polynomial.X - Polynomial.C ρ)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at i1 i2
    rw [gc_spec] at i1 i2
    refine ⟨i1, ?_⟩
    rw [shell_op, map_smul, map_smul, norm_smul, mul_pow, i2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨i1, e1⟩ := key 1 c.bmr1 (cl_v1 c h1 h2)
  obtain ⟨i2, e2⟩ := key rr c.bmrq (cl_vq c h1 h2)
  have hs : 0 ≤ t⁻¹ * √(∫ k, χ k ^ 2 * Wsym k ∂(spm P φ)) := by positivity
  rw [rhoD, ((ls_w1 c h1 h2 t).shl 1).incl, ((ls_wq c h1 h2 t).shl q).incl, one_pow, q2r, e1, e2, ← mul_add, ← integral_add i1 i2]
  refine (Real.sqrt_le_left hs).2 ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun k => mul_nonneg (sq_nonneg _) (Wsym_nonneg k))]
  exact mul_le_mul_of_nonneg_left (integral_mono (i1.add i2) hi (c.W_sum hη)) (sq_nonneg _)

omit [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] [VAddInvariantMeasure ℂ Ω P] in
/-- `t³ P_t(f/t) = 𝔼 (r f² - f³ + f⁴) - e(r)` -/
lemma PtR_scale (f : Ω → ℝ) {t : ℝ} (ht : 0 < t) : t ^ 3 * PtR P t (fun ω => t⁻¹ * f ω) = rOf t * ∫ ω, f ω ^ 2 ∂P - ∫ ω, f ω ^ 3 ∂P + ∫ ω, f ω ^ 4 ∂P - eOf t := by
  have s : ∀ n : ℕ, ∫ ω, (t⁻¹ * f ω) ^ n ∂P = t⁻¹ ^ n * ∫ ω, f ω ^ n ∂P := fun n => by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω => mul_pow _ _ _)
  rw [PtR, s, s, s, rOf, eOf]; field_simp; ring

include hη in
/-- the inequality for one field -/
lemma sigma_core (hM : 0 ≤ M) (hE : elast P φ ≠ ∞) {t : ℝ} (ht1 : 4 / 141 ≤ t) (ht2 : t ≤ 22 / 705) {Sg K w : ℝ} (hK : 0 ≤ K) (hw0 : 0 < w) (hw : ∀ k, (1 - χ k) ^ 2 ≤ w * ((1 - χ k) ^ 2 * Wsym k))
    (hS : |PtR P t (fun ω => t⁻¹ * uSR c h1 h2 ω) - Sg| ≤ K * rhoD P (uT1 P c h1 h2 t) (uTq P c h1 h2 t) * ((eLpNorm (fun ω => t⁻¹ * uSR c h1 h2 ω) 6 P).toReal ^ 3 + (eLpNorm (fun ω => t⁻¹ * uSR c h1 h2 ω) 4 P).toReal ^ 2))
    {C : ℝ} (hC0 : 0 < C) (hC : 3 / 2 * w ≤ C) :
    eOf t + t ^ 3 * Sg + C / 2 * ((elast P (uSR c h1 h2)).toReal + (elast P fun ω => φ ω - uSR c h1 h2 ω).toReal)
      - ((K * ((36 * (M * c.K)) ^ 2 + 36 * (M * c.K))) ^ 2 / 2 + (4 * (M * c.K) ^ 2 + 3 * (M * c.K)) ^ 2 * w) / C * ∫ ω, φ ω ^ 2 ∂P ≤ C * (elast P φ).toReal + energyF P (rOf t) φ := by
  have ht : 0 < t := by linarith
  have hr : 0 ≤ rOf t := by unfold rOf; nlinarith
  have hB0 : 0 ≤ M * c.K := mul_nonneg hM c.K_nonneg
  have mu := vR_meas c h1 h2
  have mh := h1.sub mu
  have bu := vR_le c h1 h2
  have bh := vh_le c h1 h2
  have s1 := split_energy (P := P) mu mh bu bh (vh_nonneg c hη h1 h2) hr
  have s2 := split_cross (P := P) mu mh hB0 bu bh
  have e0 : ∀ ω, uSR c h1 h2 ω + (φ ω - uSR c h1 h2 ω) = φ ω := fun ω => by ring
  simp only [Pi.sub_apply, e0] at s1 s2
  rw [← energyF_eq (bmem h1 h2)] at s1
  have s3 := el_split c hE
  have s4 := vh2_le c hη h1 h2 hE hw
  have s5 := v2_le (P := P) c hη h1 h2
  have s6 := PtR_scale (P := P) (uSR c h1 h2) ht
  have s8 := rho_le c hη h1 h2 hE ht
  have s11 := gc_nsq (P := P) h1 h2
  have tinv : t⁻¹ ≤ 36 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have ti := inv_pos.2 ht
  set B := M * c.K with hB
  have s9 := norms_le (P := P) (v := fun ω => t⁻¹ * uSR c h1 h2 ω) (B := 36 * B) (mu.const_mul _) (by positivity) fun ω => by
    rw [abs_mul, abs_of_pos ti]; exact mul_le_mul tinv (bu ω) (abs_nonneg _) (by norm_num)
  have s10 : √(∫ ω, (t⁻¹ * uSR c h1 h2 ω) ^ 2 ∂P) = t⁻¹ * √(∫ ω, uSR c h1 h2 ω ^ 2 ∂P) := by
    have : ∫ ω, (t⁻¹ * uSR c h1 h2 ω) ^ 2 ∂P = t⁻¹ ^ 2 * ∫ ω, uSR c h1 h2 ω ^ 2 ∂P := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω => mul_pow _ _ _)
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ti.le]
  rw [s10] at s9
  have hEU : 0 ≤ ∫ k, χ k ^ 2 * Wsym k ∂(spm P φ) := integral_nonneg fun k => mul_nonneg (sq_nonneg _) (Wsym_nonneg k)
  have hEH : 0 ≤ ∫ k, (1 - χ k) ^ 2 * Wsym k ∂(spm P φ) := integral_nonneg fun k => mul_nonneg (sq_nonneg _) (Wsym_nonneg k)
  rw [el_v c hη h1 h2 hE, el_h c hη h1 h2 hE, ENNReal.toReal_ofReal hEU, ENNReal.toReal_ofReal hEH]
  set EU := ∫ k, χ k ^ 2 * Wsym k ∂(spm P φ)
  set EH := ∫ k, (1 - χ k) ^ 2 * Wsym k ∂(spm P φ)
  set N := ‖gc P h1 h2‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  set X := √EU with hX
  set Y := √EH with hY
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have eX : X ^ 2 = EU := Real.sq_sqrt hEU
  have eY : Y ^ 2 = EH := Real.sq_sqrt hEH
  set H := √(∫ ω, (φ ω - uSR c h1 h2 ω) ^ 2 ∂P) with hH
  have eH : H ^ 2 = ∫ ω, (φ ω - uSR c h1 h2 ω) ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)
  set V := √(∫ ω, uSR c h1 h2 ω ^ 2 ∂P) with hV
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  have hU : V ≤ N := by rw [← Real.sqrt_sq hN0]; exact Real.sqrt_le_sqrt s5
  set K2 := 4 * B ^ 2 + 3 * B with hK2
  have hK2' : 0 ≤ K2 := by positivity
  set L := (36 * B) ^ 2 + 36 * B with hL
  have hL0 : 0 ≤ L := by positivity
  have a := absorb (K1 := K * L) (K2 := K2) (w := w) hw0.le (C := C) (X := X) (Y := Y) (N := N) (H := H) hC0 hC hY0 (Real.sqrt_nonneg _) (by rw [eH, eY]; exact s4) hK2' hN0
  have b1 : t ^ 3 * |PtR P t (fun ω => t⁻¹ * uSR c h1 h2 ω) - Sg| ≤ K * L * X * N := by
    have d1 : |PtR P t (fun ω => t⁻¹ * uSR c h1 h2 ω) - Sg| ≤ K * (t⁻¹ * X) * (L * (t⁻¹ * V)) :=
      hS.trans (mul_le_mul (mul_le_mul_of_nonneg_left s8 hK) s9 (by positivity) (by positivity))
    have d2 := mul_le_mul_of_nonneg_left d1 (show 0 ≤ t ^ 3 by positivity)
    have e : t ^ 3 * (K * (t⁻¹ * X) * (L * (t⁻¹ * V))) = t * (K * L * X * V) := by field_simp
    rw [e] at d2
    refine d2.trans ((mul_le_of_le_one_left (by positivity) (by linarith)).trans (mul_le_mul_of_nonneg_left hU (by positivity)))
  have b2 : t ^ 3 * Sg - K * L * X * N ≤ t ^ 3 * PtR P t (fun ω => t⁻¹ * uSR c h1 h2 ω) := by
    have c1 := mul_le_mul_of_nonneg_left (neg_abs_le (PtR P t (fun ω => t⁻¹ * uSR c h1 h2 ω) - Sg)) (show 0 ≤ t ^ 3 by positivity)
    nlinarith
  have b4 : K2 * V * H ≤ K2 * N * H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hK2') (Real.sqrt_nonneg _)
  have b5 := mul_le_mul_of_nonneg_left s3 hC0.le
  rw [← s11]
  rw [eX, eY] at a
  rw [← eH] at s1
  linarith

variable (P) in
/-- **the splitting of Theorem 9.4**: `u = χ(D) φ` (as classes of square integrable functions), and `u/t = a + b` is the decomposition into the parts near the two circles -/
structure NearSplit (η : ℝ) (χ : ℂ → ℝ) (t : ℝ) (φ u : Ω → ℝ) (a b : Lp ℂ 4 P) : Prop where
  memφ : MemLp φ 4 P
  mem : MemLp u 4 P
  eq : incl P (toL4 mem) = (R2 P).rs (incl P (toL4 memφ)) χ
  near : NearShell P η (toL4 (mem.const_mul t⁻¹)) a b

include c hη in
/-- the splitting exists -/
lemma nearSplit_exists (t : ℝ) : NearSplit P η χ t φ (uSR c h1 h2) (uT1 P c h1 h2 t) (uTq P c h1 h2 t) :=
  ⟨bmem h1 h2, vR_mem c h1 h2, by rw [incl_vR, cl_v c hη]; rfl, near_uT c hη h1 h2 t⟩

lemma toL4_congr {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) (e : f =ᵐ[P] g) : toL4 hf = toL4 hg := Lp.ext (by
  filter_upwards [toL4_coe hf, toL4_coe hg, e] with ω e1 e2 e3
  rw [e1, e2, e3])

/-- the splitting is unique -/
lemma NearSplit.unique {t : ℝ} {φ φ' u u' : Ω → ℝ} {a a' b b' : Lp ℂ 4 P} (hη : η ≤ 1 / 1000000) (e : φ =ᵐ[P] φ') (s : NearSplit P η χ t φ u a b) (s' : NearSplit P η χ t φ' u' a' b') : u =ᵐ[P] u' ∧ a = a' ∧ b = b' := by
  have e1 : toL4 s.mem = toL4 s'.mem := incl_injective (by rw [s.eq, s'.eq, toL4_congr s.memφ s'.memφ e])
  have e2 : u =ᵐ[P] u' := by
    have h := toL4_coe s'.mem
    rw [← e1] at h
    filter_upwards [toL4_coe s.mem, h] with ω h1 h2
    rw [h1] at h2; exact ofReal_injective h2
  refine ⟨e2, ?_⟩
  have e3 : toL4 (s.mem.const_mul t⁻¹) = toL4 (s'.mem.const_mul t⁻¹) := toL4_congr _ _ (e2.mono fun ω h => by simp only [h])
  have n := s.near.eq hη
  have n' := s'.near.eq hη
  rw [e3] at n
  exact ⟨n.1.trans n'.1.symm, n.2.trans n'.2.symm⟩
end

private lemma and_of_imp {a b : Prop} (h : a) (h' : a → b) : a ∧ b := ⟨h, h' h⟩

/-- **Theorem 9.4.** Let `χ₀` be a cut-off as in Section 8.1. There are `η > 0` and quadratic polynomials `x^ρ = x^ρ_t` with the values prescribed in Section 8.1 such that the following holds
for every radial cut-off `χ` that is supported in `A₁ ∪ A_q` and equal to `1` near the circles, and for every `M`. There are `C₀` and `K` such that for `C ≥ C₀`, `r = r(t)` with `t ∈ [4/141, 22/705]`
(that is, `r ∈ [352/3525, 16/141]`) and every stationary field with `|φ| ≤ M` and finite elastic energy, with `u = χ(D) φ` and `h = φ - u`,
`E_{r,C}(φ) ≥ e(r) + t³ Σ_t[u/t] + (C/2) (𝔼(Lu)² + 𝔼(Lh)²) - (K/C) 𝔼φ²`; moreover `Σ_t[u/t] ≥ 0` and `𝔼h² ≤ K 𝔼(Lh)²`.
Near minimizers, `E_{r,C}(φ) ≤ min E_{r,C} + K'/C`, satisfy `t³ Σ_t[u/t] ≤ K/C`, `𝔼(Lu)² ≤ K/C²` and `𝔼h² ≤ K/C²`. -/
theorem theorem_9_4 {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) : ∃ (η : ℝ) (X1 Xq : ℝ → Fin 3 → Polynomial ℝ), 0 < η ∧ η ≤ 1 / 1000000 ∧
    (∀ t, 4 / 141 ≤ t → t ≤ 22 / 705 → (∀ i, (X1 t i).natDegree ≤ 2) ∧ (∀ i, (Xq t i).natDegree ≤ 2) ∧ (fun i => (X1 t i).eval 1) = (Dt t).x1 ∧ (fun i => (Xq t i).eval (q ^ 2)) = (Dt t).xq) ∧
    ∀ χ, ShellCut η χ → ∀ M : ℝ, 0 ≤ M → (∃ K C₀ : ℝ, 0 ≤ K ∧ 1 ≤ C₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ), AEStronglyMeasurable φ P → (∀ᵐ ω ∂P, |φ ω| ≤ M) →
        ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 → (∃ u a b, NearSplit P η χ t φ u a b) ∧ ∀ u a b, NearSplit P η χ t φ u a b →
          0 ≤ Sigma P (Dt t) t χ₀ (fun τ i => (X1 t i).eval τ) (fun τ i => (Xq t i).eval τ) a b ∧ (elast P φ ≠ ∞ →
            ∫ ω, (φ ω - u ω) ^ 2 ∂P ≤ K * (elast P fun ω => φ ω - u ω).toReal ∧ ∀ C : ℝ, C₀ ≤ C →
              ((eOf t + t ^ 3 * Sigma P (Dt t) t χ₀ (fun τ i => (X1 t i).eval τ) (fun τ i => (Xq t i).eval τ) a b + C / 2 * ((elast P u).toReal + (elast P fun ω => φ ω - u ω).toReal)
                - K / C * ∫ ω, φ ω ^ 2 ∂P : ℝ) : EReal) ≤ energyC P (rOf t) C φ))
      ∧ ∀ K' : ℝ, ∃ K C₀ : ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ), AEStronglyMeasurable φ P → (∀ᵐ ω ∂P, |φ ω| ≤ M) →
        ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 → ∀ C : ℝ, C₀ ≤ C → energyC P (rOf t) C φ ≤ Emin (rOf t) C + ((K' / C : ℝ) : EReal) → ∀ u a b, NearSplit P η χ t φ u a b →
          t ^ 3 * Sigma P (Dt t) t χ₀ (fun τ i => (X1 t i).eval τ) (fun τ i => (Xq t i).eval τ) a b ≤ K / C ∧ (elast P u).toReal ≤ K / C ^ 2 ∧ ∫ ω, (φ ω - u ω) ^ 2 ∂P ≤ K / C ^ 2 := by
  obtain ⟨η, K₁, hη0, hη, hK₁, H⟩ := theorem_8_1.{u} hχ
  have H' : ∀ t : ℝ, ∃ p : (Fin 3 → Polynomial ℝ) × (Fin 3 → Polynomial ℝ), 4 / 141 ≤ t → t ≤ 22 / 705 → (∀ i, (p.1 i).natDegree ≤ 2) ∧ (∀ i, (p.2 i).natDegree ≤ 2)
      ∧ (fun i => (p.1 i).eval 1) = (Dt t).x1 ∧ (fun i => (p.2 i).eval (q ^ 2)) = (Dt t).xq ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (f : Ω → ℝ) (hf : MemLp f 4 P) (a b : Lp ℂ 4 P), NearShell P η (toL4 hf) a b →
        0 ≤ Sigma P (Dt t) t χ₀ (fun τ i => (p.1 i).eval τ) (fun τ i => (p.2 i).eval τ) a b
        ∧ (MemLp f 6 P → |PtR P t f - Sigma P (Dt t) t χ₀ (fun τ i => (p.1 i).eval τ) (fun τ i => (p.2 i).eval τ) a b| ≤ K₁ * rhoD P a b * ((eLpNorm f 6 P).toReal ^ 3 + (eLpNorm f 4 P).toReal ^ 2)) := fun t => by
    by_cases h : 4 / 141 ≤ t ∧ t ≤ 22 / 705
    · obtain ⟨-, X1, Xq, d1, dq, x1, xq, h⟩ := H t h.1 h.2
      exact ⟨(X1, Xq), fun _ _ => ⟨d1, dq, x1, xq, fun Ω _ _ _ P _ _ f hf a b n => ⟨(h Ω P f hf a b n).1, (h Ω P f hf a b n).2.1⟩⟩⟩
    · exact ⟨(0, 0), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose X hX using H'
  refine ⟨η, fun t => (X t).1, fun t => (X t).2, hη0, hη, fun t h1 h2 => ⟨(hX t h1 h2).1, (hX t h1 h2).2.1, (hX t h1 h2).2.2.1, (hX t h1 h2).2.2.2.1⟩, fun χ c M hM => ?_⟩
  refine and_of_imp ?_ ?_
  · obtain ⟨w, hw0, hw⟩ := c.W_h
    have hB0 : 0 ≤ M * c.K := mul_nonneg hM c.K_nonneg
    set K₀ := (K₁ * ((36 * (M * c.K)) ^ 2 + 36 * (M * c.K))) ^ 2 / 2 + (4 * (M * c.K) ^ 2 + 3 * (M * c.K)) ^ 2 * w with hK₀
    have hK₀' : 0 ≤ K₀ := by positivity
    refine ⟨max K₀ w, max 1 (3 / 2 * w), hK₀'.trans (le_max_left _ _), le_max_left _ _, fun Ω _ _ _ P _ _ φ hφ hb t ht1 ht2 => ?_⟩
    obtain ⟨g, h1, h2, e⟩ := exists_bdd hφ hb hM
    have hm : MemLp φ 4 P := (bmem (P := P) h1 h2).ae_eq e
    have s0 := nearSplit_exists (P := P) c hη h1 h2 t
    have s1 : NearSplit P η χ t φ (uSR c h1 h2) (uT1 P c h1 h2 t) (uTq P c h1 h2 t) := ⟨hm, s0.mem, by rw [s0.eq, toL4_congr s0.memφ hm e], s0.near⟩
    refine ⟨⟨_, _, _, s1⟩, fun u a b s => ?_⟩
    obtain ⟨eu, rfl, rfl⟩ := s.unique hη (ae_eq_refl φ) s1
    obtain ⟨-, -, -, -, hS⟩ := hX t ht1 ht2
    obtain ⟨p1, p2⟩ := hS Ω P _ _ _ _ s0.near
    refine ⟨p1, fun hE => ?_⟩
    have hE' : elast P g ≠ ∞ := by rwa [elast, spm_congr (bmem h1 h2) e]
    have p3 := p2 (MemLp.of_bound ((vR_meas c h1 h2).const_mul _).aestronglyMeasurable (|t⁻¹| * (M * c.K)) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (vR_le c h1 h2 ω) (abs_nonneg _)))
    have ed : (fun ω => φ ω - u ω) =ᵐ[P] fun ω => g ω - uSR c h1 h2 ω := by filter_upwards [e, eu] with ω a1 a2; rw [a1, a2]
    have hmh : MemLp (fun ω => φ ω - u ω) 4 P := hm.sub s.mem
    have x1 : elast P u = elast P (uSR c h1 h2) := by rw [elast, elast, spm_congr s.mem eu]
    have x2 : (elast P fun ω => φ ω - u ω) = elast P fun ω => g ω - uSR c h1 h2 ω := by rw [elast, elast, spm_congr hmh ed]
    have x3 : ∫ ω, (φ ω - u ω) ^ 2 ∂P = ∫ ω, (g ω - uSR c h1 h2 ω) ^ 2 ∂P := integral_congr_ae (ed.mono fun ω h => by simp only [h])
    have x4 : ∫ ω, φ ω ^ 2 ∂P = ∫ ω, g ω ^ 2 ∂P := integral_congr_ae (e.mono fun ω h => by simp only [h])
    have hEH : 0 ≤ ∫ k, (1 - χ k) ^ 2 * Wsym k ∂(spm P g) := integral_nonneg fun k => mul_nonneg (sq_nonneg _) (Wsym_nonneg k)
    rw [x1, x2, x3, x4]
    refine ⟨?_, fun C hC => ?_⟩
    · rw [el_h c hη h1 h2 hE', ENNReal.toReal_ofReal hEH]
      exact (vh2_le c hη h1 h2 hE' hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hEH)
    · have hC1 : 1 ≤ C := (le_max_left _ _).trans hC
      have hC0 : 0 < C := by linarith
      have h3 := sigma_core c hη h1 h2 hM hE' ht1 ht2 hK₁ hw0 hw p3 hC0 ((le_max_right _ _).trans hC)
      have h4 : energyC P (rOf t) C g = ((C * (elast P g).toReal + energyF P (rOf t) g : ℝ) : EReal) := by
        have k : C * (elast P g).toReal = (ENNReal.ofReal C * elast P g).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0.le]
        rw [energyC, EReal.coe_add, k, EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE')]
      rw [← energyC_congr (bmem h1 h2) e, h4]
      refine EReal.coe_le_coe_iff.2 (le_trans ?_ h3)
      have h5 : K₀ / C * ∫ ω, g ω ^ 2 ∂P ≤ max K₀ w / C * ∫ ω, g ω ^ 2 ∂P := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hC0.le) (integral_nonneg fun ω => sq_nonneg _)
      linarith
  · rintro ⟨K, C₀, hK, hC₀, h⟩ K'
    refine ⟨(1 + K) * (2 * (|K'| + K * M ^ 2)), C₀, fun Ω _ _ _ P _ _ φ hφ hb t ht1 ht2 C hC he u a b s => ?_⟩
    have hC0 : 0 < C := by linarith
    have h3 : energyC P (rOf t) C φ ≤ ((eOf t + K' / C : ℝ) : EReal) := by
      rw [EReal.coe_add]; exact he.trans (add_le_add_left (Emin_le_eOf t hC0) _)
    have hE : elast P φ ≠ ∞ := by
      have h4 := (energyC_le_iff.1 h3).1
      intro h5
      rw [h5, ENNReal.mul_top (by simpa using hC0)] at h4
      exact h4 rfl
    obtain ⟨hs, h4⟩ := (h Ω P φ hφ hb t ht1 ht2).2 u a b s
    obtain ⟨h7, h4⟩ := h4 hE
    have h5 := EReal.coe_le_coe_iff.1 ((h4 C hC).trans h3)
    have h6 : ∫ ω, φ ω ^ 2 ∂P ≤ M ^ 2 := by
      have := integral_mono_ae (int2 s.memφ) (integrable_const (M ^ 2)) (hb.mono fun ω hω => by
        simp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
      simpa using this
    set Sg := Sigma P (Dt t) t χ₀ (fun τ i => ((X t).1 i).eval τ) (fun τ i => ((X t).2 i).eval τ) a b
    have k1 : 0 ≤ t ^ 3 * Sg := mul_nonneg (by have : 0 ≤ t := by linarith
                                               positivity) hs
    have k2 : 0 ≤ (elast P u).toReal := ENNReal.toReal_nonneg
    have k3 : 0 ≤ (elast P fun ω => φ ω - u ω).toReal := ENNReal.toReal_nonneg
    have k4 : K / C * ∫ ω, φ ω ^ 2 ∂P ≤ K * M ^ 2 / C := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hK) hC0.le
    have k5 : K' / C ≤ |K'| / C := div_le_div_of_nonneg_right (le_abs_self _) hC0.le
    set D := |K'| + K * M ^ 2 with hD
    have hD0 : 0 ≤ D := by positivity
    have k6 : |K'| / C + K * M ^ 2 / C = D / C := by rw [hD, add_div]
    have k7 : t ^ 3 * Sg + C / 2 * ((elast P u).toReal + (elast P fun ω => φ ω - u ω).toReal) ≤ D / C := by linarith
    have k8 : (elast P u).toReal + (elast P fun ω => φ ω - u ω).toReal ≤ 2 * D / C ^ 2 := by
      have a1 : C / 2 * ((elast P u).toReal + (elast P fun ω => φ ω - u ω).toReal) ≤ D / C := by linarith
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hC0] at a1
      linarith [show C / 2 * ((elast P u).toReal + (elast P fun ω => φ ω - u ω).toReal) * C * 2 = ((elast P u).toReal + (elast P fun ω => φ ω - u ω).toReal) * C ^ 2 by ring]
    have k9 : 2 * D / C ^ 2 ≤ (1 + K) * (2 * D) / C ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    refine ⟨?_, by linarith, ?_⟩
    · have a1 : t ^ 3 * Sg ≤ D / C := by linarith [mul_nonneg (half_pos hC0).le (add_nonneg k2 k3)]
      exact a1.trans (div_le_div_of_nonneg_right (by nlinarith) hC0.le)
    · refine h7.trans ?_
      have a1 : K * (elast P fun ω => φ ω - u ω).toReal ≤ K * (2 * D / C ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hK
      refine a1.trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
end Dodecagonal
