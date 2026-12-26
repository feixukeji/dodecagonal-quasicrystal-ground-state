import Dodecagonal.Hess2

/-! # Theorem 9.7: the second variation at a dodecagonal quasicrystal -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped InnerProductSpace ENNReal

section
variable {Ω : Type u} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

lemma l2_int (g : Lp ℂ 2 P) : MemLp (fun ω => ‖g ω‖) 2 P := (Lp.memLp g).norm

/-- the quadratic form of a bounded weight -/
noncomputable def qf (P : Measure Ω) (w : Ω → ℝ) (g : Lp ℂ 2 P) : ℝ := ∫ ω, w ω * ‖g ω‖ ^ 2 ∂P

lemma qf_int {w : Ω → ℝ} {B : ℝ} (hw : Measurable w) (hB : ∀ ω, |w ω| ≤ B) (g : Lp ℂ 2 P) : Integrable (fun ω => w ω * ‖g ω‖ ^ 2) P :=
  (l2_int g).integrable_sq.bdd_mul hw.aestronglyMeasurable (Eventually.of_forall hB)

lemma qf_add {w : Ω → ℝ} {B : ℝ} (hw : Measurable w) (hB : ∀ ω, |w ω| ≤ B) (hB0 : 0 ≤ B) (g h : Lp ℂ 2 P) : |qf P w (g + h) - qf P w g| ≤ 2 * B * (‖g‖ * ‖h‖) + B * ‖h‖ ^ 2 := by
  have hgh : Integrable (fun ω => ‖g ω‖ * ‖h ω‖) P := (l2_int g).integrable_mul (l2_int h)
  have hh := (l2_int h).integrable_sq
  have c := cs_real (l2_int g) (l2_int h)
  rw [← l2_norm_sq, ← l2_norm_sq, ← mul_pow] at c
  have c' := abs_le_of_sq_le_sq' c (by positivity) |>.2
  rw [qf, qf, ← integral_sub (qf_int hw hB _) (qf_int hw hB _)]
  refine (abs_integral_le_integral_abs).trans ?_
  have h1 : ∫ ω, |w ω * ‖(g + h : Lp ℂ 2 P) ω‖ ^ 2 - w ω * ‖g ω‖ ^ 2| ∂P ≤ ∫ ω, (2 * B * (‖g ω‖ * ‖h ω‖) + B * ‖h ω‖ ^ 2) ∂P := by
    refine integral_mono_ae ((qf_int hw hB _).sub (qf_int hw hB _)).abs ((hgh.const_mul _).add (hh.const_mul _)) ?_
    filter_upwards [Lp.coeFn_add g h] with ω hω
    rw [hω, Pi.add_apply, ← mul_sub, abs_mul]
    have h2 := norm_add_le (g ω) (h ω)
    have h3 := norm_sub_norm_le (g ω) (-(h ω))
    rw [norm_neg, sub_neg_eq_add] at h3
    have a0 := norm_nonneg (g ω)
    have b0 := norm_nonneg (h ω)
    have s0 := norm_nonneg (g ω + h ω)
    have h4 : |‖g ω + h ω‖ ^ 2 - ‖g ω‖ ^ 2| ≤ 2 * (‖g ω‖ * ‖h ω‖) + ‖h ω‖ ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith
    refine (mul_le_mul (hB ω) h4 (abs_nonneg _) hB0).trans (le_of_eq (by ring))
  refine h1.trans ?_
  rw [integral_add (hgh.const_mul _) (hh.const_mul _), integral_const_mul, integral_const_mul, ← l2_norm_sq]
  nlinarith

lemma rs_norm_le' {a : ℂ → ℝ} (ha : Bmr a) {B : ℝ} (hB : ∀ k, |a k| ≤ B) (g : Lp ℂ 2 P) : ‖(R2 P).rs g a‖ ≤ B * ‖g‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow]
  conv_rhs => rw [← Rep.rs_one (R := R2 P) g, rs_nsq ⟨measurable_const, 1, fun _ => by simp⟩, ← integral_const_mul]
  rw [rs_nsq ha]
  refine integral_mono (bmr_sq ha _) (integrable_const _) fun k => ?_
  simp only
  rw [one_pow, mul_one, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB k) 2

lemma rs_tendsto {a : ℂ → ℝ} (ha : Bmr a) {G : ℕ → Lp ℂ 2 P} {g : Lp ℂ 2 P} (h : Tendsto G atTop (𝓝 g)) : Tendsto (fun n => (R2 P).rs (G n) a) atTop (𝓝 ((R2 P).rs g a)) := by
  obtain ⟨B, hB⟩ := ha.2
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using h.const_mul B)
  have e : (R2 P).rs (G n) a - (R2 P).rs g a = (R2 P).rs (G n - g) a := by
    have := (R2 P).rs_vadd ha (G n - g) g
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  rw [e]; exact rs_norm_le' ha hB _

lemma qf_tendsto {w : Ω → ℝ} {B : ℝ} (hw : Measurable w) (hB : ∀ ω, |w ω| ≤ B) (hB0 : 0 ≤ B) {G : ℕ → Lp ℂ 2 P} {g : Lp ℂ 2 P} (h : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun n => qf P w (G n)) atTop (𝓝 (qf P w g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using (((h.const_mul ‖g‖).const_mul (2 * B)).add ((h.pow 2).const_mul B)))
  have := qf_add hw hB hB0 g (G n - g)
  rwa [add_sub_cancel] at this

/-- bounded real functions are dense -/
lemma exists_bdd_seq {v : Ω → ℝ} (hv : MemLp v 2 P) {g : Lp ℂ 2 P} (hg : g =ᵐ[P] fun ω => (v ω : ℂ)) :
    ∃ (s : ℕ → Ω → ℝ) (M : ℕ → ℝ) (h1 : ∀ n, Measurable (s n)) (h2 : ∀ n ω, |s n ω| ≤ M n), Tendsto (fun n => gc P (h1 n) (h2 n)) atTop (𝓝 g) := by
  have h := fun n : ℕ => hv.exists_simpleFunc_eLpNorm_sub_lt (by norm_num) (ε := ENNReal.ofReal (1 / ((n : ℝ) + 1))) (by simp; positivity)
  choose s hs hm using h
  have hb : ∀ n, ∃ M, ∀ ω, |s n ω| ≤ M := fun n => by
    obtain ⟨M, hM⟩ := (s n).exists_forall_norm_le
    exact ⟨M, hM⟩
  choose M hM using hb
  refine ⟨fun n => s n, M, fun n => (s n).measurable, hM, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Lp.norm_def]
  have e0 : eLpNorm (gc P (s n).measurable (hM n) - g : Lp ℂ 2 P) 2 P = eLpNorm (v - ⇑(s n)) 2 P := by
    have e1 : ∀ᵐ ω ∂P, ‖(gc P (s n).measurable (hM n) - g : Lp ℂ 2 P) ω‖ = ‖(v - ⇑(s n)) ω‖ := ?_
    · exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (hv.aestronglyMeasurable.sub (s n).aestronglyMeasurable) e1
    filter_upwards [Lp.coeFn_sub (gc P (s n).measurable (hM n)) g, gc_ae (P := P) (s n).measurable (hM n), hg] with ω e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3, Pi.sub_apply, ← ofReal_sub, Complex.norm_real, ← norm_neg, neg_sub]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (e0.le.trans (hs n).le)
end

/-- second variation, near part, square integrable perturbations -/
theorem hess_near_l2 {M : ℝ} (hM : 0 ≤ M) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ v : Ω → ℝ), Measurable φ → (∀ ω, |φ ω| ≤ M) → MemLp v 2 P →
      elast P φ = 0 → ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 → energyF P (rOf t) φ = eOf t → ∀ g : Lp ℂ 2 P, g =ᵐ[P] (fun ω => (v ω : ℂ)) →
        -(K * (‖(R2 P).rs g fun k => chi k * √(Wsym k)‖ * ‖g‖)) ≤ qf P (fun ω => 2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2) ((R2 P).rs g chi) := by
  obtain ⟨K, hK, h⟩ := hess_near.{u} hM
  refine ⟨K, hK, fun Ω _ _ _ P _ _ φ v h1 h2 hv h0 t ht1 ht2 hen g hg => ?_⟩
  obtain ⟨s, N, m1, m2, hG⟩ := exists_bdd_seq hv hg
  have hwm : Measurable fun ω => 2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2 := ((h1.const_mul 6).const_sub _).add ((h1.pow_const 2).const_mul 12)
  have hwb : ∀ ω, |2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2| ≤ |2 * rOf t| + 6 * M + 12 * M ^ 2 := fun ω => by
    have k1 := h2 ω
    have k2 : φ ω ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) k1 2
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add_right ?_ _)) ?_)
    · rw [abs_mul, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]; linarith
    · rw [abs_of_nonneg (by positivity)]; linarith
  have lim1 := qf_tendsto (P := P) hwm hwb (by positivity) (rs_tendsto chi_bmr hG)
  have lim2 := (((rs_tendsto chiW_bmr hG).norm.mul hG.norm).const_mul K).neg
  refine le_of_tendsto_of_tendsto' lim2 lim1 fun n => ?_
  refine (h Ω P φ (s n) (N n) h1 h2 (m1 n) (m2 n) h0 t ht1 ht2 hen).trans (le_of_eq ?_)
  rw [qf]
  refine integral_congr_ae ?_
  have e : ((R2 P).rs (gc P (m1 n) (m2 n)) chi : Lp ℂ 2 P) =ᵐ[P] fun ω => (uR (m1 n) (m2 n) ω : ℂ) := by
    rw [← cl_u (bmc (m1 n) (m2 n)) (gc_ae (m1 n) (m2 n))]
    exact (cl_coe _).trans (Eventually.of_forall fun ω => uR_eq (m1 n) (m2 n) ω)
  filter_upwards [e] with ω hω
  rw [hω, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma hess_absorb {K B w C X Y N H q qn : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hw : 0 < w) (hC : 0 < C) (hC' : 2 * B * w ≤ C) (hH : H ^ 2 ≤ w * Y ^ 2)
    (h1 : -(K * (X * N)) ≤ qn) (h2 : qn - (2 * B * (N * H) + B * H ^ 2) ≤ q) : -(C * (X ^ 2 + Y ^ 2)) - (K ^ 2 / 2 + 2 * B ^ 2 * w) / C * N ^ 2 ≤ q := by
  have a1 : K * (X * N) ≤ C / 2 * X ^ 2 + K ^ 2 / 2 / C * N ^ 2 := by
    have h : 0 ≤ (C * X - K * N) ^ 2 / (2 * C) := by positivity
    have e : (C * X - K * N) ^ 2 / (2 * C) = C / 2 * X ^ 2 + K ^ 2 / 2 / C * N ^ 2 - K * (X * N) := by field_simp; ring
    linarith
  have a2 : 2 * B * (N * H) ≤ C / (2 * w) * H ^ 2 + 2 * B ^ 2 * w / C * N ^ 2 := by
    have h : 0 ≤ (C * H - 2 * B * w * N) ^ 2 / (2 * w * C) := by positivity
    have e : (C * H - 2 * B * w * N) ^ 2 / (2 * w * C) = C / (2 * w) * H ^ 2 + 2 * B ^ 2 * w / C * N ^ 2 - 2 * B * (N * H) := by field_simp; ring
    linarith
  have a3 : C / (2 * w) * H ^ 2 ≤ C / 2 * Y ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hH (by positivity)).trans (le_of_eq ?_); field_simp
  have a4 : B * H ^ 2 ≤ C / 2 * Y ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hH hB).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hC' (sq_nonneg Y)]
  have e : (K ^ 2 / 2 + 2 * B ^ 2 * w) / C * N ^ 2 = K ^ 2 / 2 / C * N ^ 2 + 2 * B ^ 2 * w / C * N ^ 2 := by ring
  rw [e]
  nlinarith [mul_nonneg hC.le (sq_nonneg X)]

/-- **Theorem 9.7**, general form: the second variation of `E_{r,C}` at a bounded sharp minimizer `φ`. -/
theorem theorem_9_7' {M : ℝ} (hM : 0 ≤ M) : ∃ K C₀ : ℝ, 0 ≤ K ∧ 1 ≤ C₀ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ v : Ω → ℝ), AEStronglyMeasurable φ P → (∀ᵐ ω ∂P, |φ ω| ≤ M) → MemLp v 4 P →
      elast P φ = 0 → elast P v ≠ ∞ → ∀ t : ℝ, 4 / 141 ≤ t → t ≤ 22 / 705 → energyF P (rOf t) φ = eOf t → ∀ C : ℝ, C₀ ≤ C →
        C / 4 * (elast P v).toReal - K / C * ∫ ω, v ω ^ 2 ∂P ≤ 2 * C * (elast P v).toReal + ∫ ω, (2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2) * v ω ^ 2 ∂P := by
  obtain ⟨K, hK, h⟩ := hess_near_l2.{u} hM
  set B : ℝ := 2 + 6 * M + 12 * M ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨K ^ 2 / 2 + 2 * B ^ 2 * 200000 ^ 2, max 1 (2 * B * 200000 ^ 2), by positivity, le_max_left _ _, fun Ω _ _ _ P _ _ φ' v hφ hb hv h0 hE t ht1 ht2 hen C hC => ?_⟩
  have hC0 : 0 < C := by linarith [le_max_left (1 : ℝ) (2 * B * 200000 ^ 2)]
  have hC2 : 2 * B * 200000 ^ 2 ≤ C := (le_max_right _ _).trans hC
  obtain ⟨φ, h1, h2, e⟩ := exists_bdd hφ hb hM
  have m4 := bmem (P := P) h1 h2
  have h0' : elast P φ = 0 := by rw [elast, spm_congr m4 e]; exact h0
  have hen' : energyF P (rOf t) φ = eOf t := by
    rw [← hen, energyF, energyF]
    exact integral_congr_ae (e.mono fun ω hω => by simp only [hω])
  have eI : ∫ ω, (2 * rOf t - 6 * φ' ω + 12 * φ' ω ^ 2) * v ω ^ 2 ∂P = ∫ ω, (2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2) * v ω ^ 2 ∂P :=
    integral_congr_ae (e.mono fun ω hω => by simp only [hω])
  rw [eI]
  -- the class of `v`
  set g := incl P (toL4 hv) with hg
  have hga : g =ᵐ[P] fun ω => (v ω : ℂ) := (incl_coe _).trans (toL4_coe hv)
  have hsp : spm P v = (R2 P).spec g := spm_class hv hga
  have hv2 : MemLp v 2 P := hv.mono_exponent (by norm_num)
  have hrt : |2 * rOf t| ≤ 2 := by
    rw [abs_of_nonneg (by have := rOf_nonneg' ht1 ht2; positivity), rOf]; nlinarith
  have hwm : Measurable fun ω => 2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2 := ((h1.const_mul 6).const_sub _).add ((h1.pow_const 2).const_mul 12)
  have hwb : ∀ ω, |2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2| ≤ B := fun ω => by
    have k1 := h2 ω
    have k2 : φ ω ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) k1 2
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hrt ?_)) ?_)
    · rw [abs_mul, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]; linarith
    · rw [abs_of_nonneg (by positivity)]; linarith
  have q0 := h Ω P φ v h1 h2 hv2 h0' t ht1 ht2 hen' g hga
  have q1 := qf_add hwm hwb hB0 ((R2 P).rs g chi) ((R2 P).rs g fun k => 1 - chi k)
  have q2 : (R2 P).rs g chi + (R2 P).rs g (fun k => 1 - chi k) = g := by
    rw [← (R2 P).rs_add chi_bmr chi_bmr']
    simp only [add_sub_cancel]
    exact Rep.rs_one (R := R2 P) g
  rw [q2] at q1
  have q3 : qf P (fun ω => 2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2) g = ∫ ω, (2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2) * v ω ^ 2 ∂P := by
    rw [qf]
    refine integral_congr_ae ?_
    filter_upwards [hga] with ω hω
    rw [hω, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have q4 : ‖g‖ ^ 2 = ∫ ω, v ω ^ 2 ∂P := by
    rw [l2_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hga] with ω hω
    rw [hω, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have eX : ‖(R2 P).rs g fun k => chi k * √(Wsym k)‖ ^ 2 = EU P v := by
    rw [rs_nsq chiW_bmr, ← hsp, EU]
    exact integral_congr_ae (Eventually.of_forall fun k => by simp only [mul_pow, Real.sq_sqrt (Wsym_nonneg k)])
  have eY : √(EH P v) ^ 2 = EH P v := Real.sq_sqrt (EH_nonneg v)
  have eH : ‖(R2 P).rs g fun k => 1 - chi k‖ ^ 2 ≤ 200000 ^ 2 * √(EH P v) ^ 2 := by
    rw [rs_nsq chi_bmr', eY, ← hsp, EH, ← integral_const_mul]
    exact integral_mono (hsp ▸ bmr_sq chi_bmr' _) ((mulW_int hE chi_bmr'.1 chi_abs').const_mul _) W_h
  have hle : ‖(R2 P).rs g chi‖ ≤ ‖g‖ := rs_norm_le chi_bmr chi_abs g
  have hsum := split_le hE
  set H := ‖(R2 P).rs g fun k => 1 - chi k‖ with hHdef
  have hH0 : 0 ≤ H := norm_nonneg _
  have q5 := hess_absorb (K := K) (B := B) (w := 200000 ^ 2) (C := C) (X := ‖(R2 P).rs g fun k => chi k * √(Wsym k)‖) (Y := √(EH P v)) (N := ‖g‖) (H := H)
    (qn := qf P (fun ω => 2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2) ((R2 P).rs g chi)) (q := qf P (fun ω => 2 * rOf t - 6 * φ ω + 12 * φ ω ^ 2) g) hK hB0 (by norm_num) hC0 hC2 eH q0 (by
      have a1 := (abs_le.1 q1).1
      have a2 : 2 * B * (‖(R2 P).rs g chi‖ * H) ≤ 2 * B * (‖g‖ * H) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hH0) (by positivity)
      linarith)
  rw [eX, eY, q3, q4] at q5
  have h9 := mul_le_mul_of_nonneg_left hsum hC0.le
  have h10 : 0 ≤ C * (elast P v).toReal := mul_nonneg hC0.le ENNReal.toReal_nonneg
  linarith

/-- **Theorem 9.7 (second variation).** Let `U` be a dodecagonal quasicrystal of amplitude `t = t(r)`, `r ∈ [352/3525, 16/141]`, and let
`v` be a real field on the same probability space (jointly stationary with `U`) with `𝔼 v⁴ < ∞` and `𝔼 (Lv)² < ∞`. Then for `C ≥ C₀`
`𝔼 [2 C (Lv)² + f''(U) v²] ≥ (C/4) 𝔼 (Lv)² - (K/C) 𝔼 v²`, where `f''(s) = 2 r - 6 s + 12 s²`. -/
theorem theorem_9_7 : ∃ K C₀ : ℝ, 0 ≤ K ∧ 1 ≤ C₀ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (U v : Ω → ℝ) (t : ℝ), 4 / 141 ≤ t → t ≤ 22 / 705 → IsQCField P t U → MemLp v 4 P →
      elast P v ≠ ∞ → ∀ C : ℝ, C₀ ≤ C →
        C / 4 * (elast P v).toReal - K / C * ∫ ω, v ω ^ 2 ∂P ≤ 2 * C * (elast P v).toReal + ∫ ω, (2 * rOf t - 6 * U ω + 12 * U ω ^ 2) * v ω ^ 2 ∂P := by
  obtain ⟨K, C₀, hK, hC₀, h⟩ := theorem_9_7'.{u} (M := 1) zero_le_one
  refine ⟨K, C₀, hK, hC₀, fun Ω _ _ _ P _ _ U v t ht1 ht2 hU hv hE C hC => ?_⟩
  have hm : MemLp U 4 P := hU.memLp
  refine h Ω P U v hm.aestronglyMeasurable ?_ hv ((elast_eq_zero hm).2 hU.sharp) hE t ht1 ht2 hU.energy C hC
  obtain ⟨w, hw, Λ, h1, h2, h3, h4⟩ := hU
  filter_upwards [h4] with ω hω
  rw [hω]
  have h5 := (qcT t).f_bound (gens w) (Λ ω)
  rw [Real.norm_eq_abs] at h5
  refine h5.trans ?_
  have h6 : ∑ i, ‖(qcT t).c i‖ = 24 * t := by
    simp [qcT, abs_of_nonneg (show 0 ≤ t by linarith)]
  rw [h6]; linarith
end Dodecagonal
