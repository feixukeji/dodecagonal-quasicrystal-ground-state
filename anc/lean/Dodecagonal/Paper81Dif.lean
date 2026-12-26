import Dodecagonal.Paper81Cut

/-! # The change of the cut-off: the estimate -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap ENNReal InnerProductSpace
open Rep Cir

namespace P81

lemma remM_scale {Q : Type*} [CommRing Q] (S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q) (m : ℕ) :
    RemM (S * S) h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m = RemM 1 h z₁ z₂ z₃ z₄ (S * w₁) (S * w₂) (S * w₃) (S * w₄) m := by
  have a1 : ∀ x y : Q, (x * (h * (S * w₃ - S * w₄))) ^ (2 * m) = (x * (h * (w₃ - w₄))) ^ (2 * m) * (S * S) ^ m := fun x _ => by
    rw [show x * (h * (S * w₃ - S * w₄)) = x * (h * (w₃ - w₄)) * S by ring, mul_pow, pow_mul S, sq]
  have a2 : ∀ x : Q, (h * (S * w₁ - S * w₂) * x) ^ (2 * m) = (h * (w₁ - w₂) * x) ^ (2 * m) * (S * S) ^ m := fun x => by
    rw [show h * (S * w₁ - S * w₂) * x = h * (w₁ - w₂) * x * S by ring, mul_pow, pow_mul S, sq]
  have a3 : (h * (z₁ - z₂) * (h * (S * w₁ - S * w₂)) * (h * (z₃ - z₄) * (h * (S * w₃ - S * w₄)))) ^ m = (h * (z₁ - z₂) * (h * (w₁ - w₂)) * (h * (z₃ - z₄) * (h * (w₃ - w₄)))) ^ m * (S * S) ^ m := by
    rw [← mul_pow]; congr 1; ring
  simp only [RemM, a1 _ (0 : Q), a2, a3, one_pow, mul_one]

/-- the inverse squared radius -/
noncomputable def sq' (t : Bool) : ℝ := 1 / rsq t
lemma cutp_ideal {k : Polynomial ℝ} {M : ℕ} {κ : ℕ → ℝ} {t t' : Bool} (htt : t = false ∨ t' = true)
    (hk : k = ∑ m ∈ Finset.range M, Polynomial.C (κ m) * ((1 - Polynomial.C (1 / (4 * rsq t)) * Polynomial.X) * (1 - Polynomial.C (1 / (4 * rsq t')) * Polynomial.X)) ^ m) :
    cutp k M κ (sq' t) (sq' t') ∈ cirIdeal (fun i => rsq ((![t, t, t', t'] : Fin 4 → Bool) i)) := by
  set ty : Fin 4 → Bool := ![t, t, t', t']
  have hr := rr_pos
  have r0 : ∀ t, rsq t ≠ 0 := fun t => by cases t; exacts [one_ne_zero, hr.ne']
  have hz := qz4 ty
  have hw := qw4 ty
  have hu : (2 : Qt ty) * algebraMap ℝ (Qt ty) (1 / 2) = 1 := by rw [← map_ofNat (algebraMap ℝ (Qt ty)) 2, ← map_mul]; norm_num
  rw [← qm_zero, cutp, map_mul, qm_tt, qm_bfp ty 0 k 1 M κ (ρ := rsq t) (ρ' := rsq t') hk rfl rfl rfl rfl (by rw [sq', mul_one_div_cancel (r0 t)]) (by rw [sq', mul_one_div_cancel (r0 t')])
    (by rw [sq']; have := r0 t; field_simp; norm_num) (by rw [sq']; have := r0 t'; field_simp; norm_num) hz hw]
  rw [map_zero, zero_add, one_pow, map_one, one_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [mul_left_comm]
  have hR : algebraMap ℝ (Qt ty) (rsq t') * algebraMap ℝ (Qt ty) (sq' t') = 1 := by rw [← map_mul, sq', mul_one_div_cancel (r0 t'), map_one]
  have key : (qz ty 0 + qz ty 1) * (qw ty 0 + qw ty 1) * RemM (algebraMap ℝ (Qt ty) (sq' t) * algebraMap ℝ (Qt ty) (sq' t')) (algebraMap ℝ (Qt ty) (1 / 2)) (qz ty 0) (qz ty 1) (qz ty 2) (qz ty 3) (qw ty 0) (qw ty 1) (qw ty 2) (qw ty 3) m = 0 := by
    have w0 := qzw ty 0
    have w1 := qzw ty 1
    have w2 := qzw ty 2
    have w3 := qzw ty 3
    change _ = algebraMap ℝ (Qt ty) (rsq t) at w0 w1
    change _ = algebraMap ℝ (Qt ty) (rsq t') at w2 w3
    cases t
    · have e1 : algebraMap ℝ (Qt ty) (sq' false) = 1 := by rw [sq', rsq_f, one_div_one, map_one]
      rw [rsq_f, map_one] at w0 w1
      rw [e1, one_mul]
      exact remM_tau w0 w1 w2 w3 hR hz hw hu m
    · obtain rfl : t' = true := by rcases htt with h | h; exacts [absurd h (by decide), h]
      set Sv := algebraMap ℝ (Qt ty) (sq' true) with hS
      have g : ∀ i, qz ty i * qw ty i = algebraMap ℝ (Qt ty) (rsq true) → qz ty i * (Sv * qw ty i) = 1 := fun i h => by rw [mul_left_comm, h, mul_comm, hR]
      have h := remM_tau (R := 1) (S := 1) (g 0 w0) (g 1 w1) (g 2 w2) (g 3 w3) (mul_one 1) hz (by rw [← mul_add, ← mul_add, ← mul_add, hw, mul_zero]) hu m
      rw [remM_scale]
      calc _ = algebraMap ℝ (Qt ty) (rsq true) * Sv * ((qz ty 0 + qz ty 1) * (qw ty 0 + qw ty 1)) * RemM 1 (algebraMap ℝ (Qt ty) (1 / 2)) (qz ty 0) (qz ty 1) (qz ty 2) (qz ty 3) (Sv * qw ty 0) (Sv * qw ty 1) (Sv * qw ty 2) (Sv * qw ty 3) m := by rw [hR, one_mul]
        _ = algebraMap ℝ (Qt ty) (rsq true) * ((qz ty 0 + qz ty 1) * (Sv * qw ty 0 + Sv * qw ty 1) * RemM 1 (algebraMap ℝ (Qt ty) (1 / 2)) (qz ty 0) (qz ty 1) (qz ty 2) (qz ty 3) (Sv * qw ty 0) (Sv * qw ty 1) (Sv * qw ty 2) (Sv * qw ty 3) m) := by ring
        _ = 0 := by rw [h, mul_zero]
  rw [key, mul_zero]

/-- the multiplier `(χ₀² - c²)/τ` is smooth -/
theorem exists_cut {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) (c : Polynomial ℝ) (c0 : c.eval 0 = 1) :
    ∃ (m : Cut0) (h : ℝ → ℝ), Lb h ∧ (∀ k ∈ Bal, m.f k = ((h (‖k‖ ^ 2) : ℝ) : ℂ)) ∧ (∀ y, (starRingEnd ℂ) (m.kr y) = m.kr y) ∧ ∀ τ, 0 ≤ τ → h τ * τ = χ₀ τ ^ 2 - c.eval τ ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : Polynomial ℝ, c ^ 2 - 1 = Polynomial.X * r := by
    have : (c ^ 2 - 1).IsRoot 0 := by simp [Polynomial.IsRoot, c0]
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.2 this
    exact ⟨r, by rw [hr]; simp⟩
  have hr' : ∀ τ, c.eval τ ^ 2 - 1 = τ * r.eval τ := fun τ => by have := congrArg (Polynomial.eval τ) hr; simpa using this
  let g : ℝ → ℝ := fun τ => (χ₀ τ ^ 2 - 1) / τ
  let h : ℝ → ℝ := fun τ => g τ - r.eval τ
  have g0 : ∀ τ, 0 ≤ τ → τ ≤ 1 / 40 → g τ = 0 := fun τ h0 h1 => by simp only [g]; rw [hχ.one τ h0 h1]; simp
  have lg : Lb g := by
    refine ⟨((hχ.smooth.continuous.measurable.pow_const 2).sub_const 1).div measurable_id, 40, fun τ h0 _ => ?_⟩
    rcases le_or_gt τ (1 / 40) with h1 | h1
    · rw [g0 τ h0 h1]; norm_num
    · have a := hχ.nonneg τ h0
      have b := hχ.le_one τ h0
      have hp : 0 < τ := by linarith
      simp only [g]
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
      constructor <;> nlinarith
  have cg : ContDiff ℝ sminf fun k : ℂ => g (‖k‖ ^ 2) := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k = 0
    · subst hk
      have : (fun k : ℂ => g (‖k‖ ^ 2)) =ᶠ[𝓝 0] fun _ => 0 := by
        have h1 : ∀ᶠ k : ℂ in 𝓝 0, ‖k‖ ^ 2 < 1 / 40 := by
          have : Tendsto (fun k : ℂ => ‖k‖ ^ 2) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ 2)) := nsq_cont.tendsto 0
          exact this.eventually (gt_mem_nhds (by norm_num))
        filter_upwards [h1] with k hk
        exact g0 _ (sq_nonneg _) hk.le
      exact contDiffAt_const.congr_of_eventuallyEq this
    · have h1 : ContDiff ℝ sminf fun k : ℂ => ‖k‖ ^ 2 := contDiff_norm_sq ℝ
      exact ((((hχ.smooth.comp h1).pow 2).sub contDiff_const).contDiffAt).div h1.contDiffAt (by positivity)
  have ch : ContDiff ℝ sminf fun k : ℂ => h (‖k‖ ^ 2) := by
    have h1 : ContDiff ℝ sminf fun k : ℂ => ‖k‖ ^ 2 := contDiff_norm_sq ℝ
    exact cg.sub ((Polynomial.contDiff_aeval (𝕜 := ℝ) r sminf).comp h1)
  let b : Cut0 := rcut 0 17 18 (by norm_num) (by norm_num)
  have hb : ∀ k, b.f k = (rbp 0 17 18 (by norm_num) (by norm_num) k : ℂ) := fun k => rfl
  let m : Cut0 :=
    { f := fun k => b.f k * ((h (‖k‖ ^ 2) : ℝ) : ℂ)
      smooth := b.smooth.mul (Complex.ofRealCLM.contDiff.comp ch)
      supp := b.supp.mul_right }
  refine ⟨m, h, lg.sub (Lb.of_cont r.continuous), fun k hk => ?_, fun y => Cut0.kr_real m (fun k => ?_) (fun k => ?_) y, fun τ h0 => ?_⟩
  · change b.f k * _ = _
    have : b.f k = 1 := rcut_one (by rw [sub_zero, abs_of_nonneg (sq_nonneg _)]; have : ‖k‖ ^ 2 ≤ 16 := hk; linarith)
    rw [this, one_mul]
  · change (starRingEnd ℂ) (b.f k * _) = b.f k * _
    rw [hb, map_mul, conj_ofReal, conj_ofReal]
  · change b.f (-k) * _ = b.f k * _
    rw [hb, hb, rbp, rbp, norm_neg]
  · simp only [h, g]
    rcases eq_or_ne τ 0 with h1 | h1
    · subst h1; rw [mul_zero, hχ.one 0 le_rfl (by norm_num), c0]; ring
    · rw [sub_mul, div_mul_cancel₀ _ h1, mul_comm (r.eval τ), ← hr']; ring

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
lemma mult_congr {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X} {φ φ' : ℝ → ℝ} (h : ∀ τ, 0 ≤ τ → φ τ = φ' τ) (f : X) : mult R φ f = mult R φ' f := by
  rw [mult, mult]; congr 1; funext k; exact h _ (sq_nonneg _)
lemma Lam_congr (k : Polynomial ℝ) (M : ℕ) (κ : ℕ → ℝ) (s s' : ℝ) {φ φ' : ℝ → ℝ} (h : ∀ τ, 0 ≤ τ → φ τ = φ' τ) (u v : smAlg Ω) : Lam P k M κ s s' φ u v = Lam P k M κ s s' φ' u v := by
  simp only [Lam, mult_congr (R := R2 P) h, mult_congr (R := R2 P) (φ := fun τ => φ τ * k.eval τ) (φ' := fun τ => φ' τ * k.eval τ) fun τ h0 => by rw [h τ h0]]
end

theorem Lam_est {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) {c : Polynomial ℝ} (c0 : c.eval 0 = 1) {k : Polynomial ℝ} {M : ℕ} {κ : ℕ → ℝ} {t t' : Bool} (htt : t = false ∨ t' = true)
    (hk : k = ∑ m ∈ Finset.range M, Polynomial.C (κ m) * ((1 - Polynomial.C (1 / (4 * rsq t)) * Polynomial.X) * (1 - Polynomial.C (1 / (4 * rsq t')) * Polynomial.X)) ^ m)
    {e₀ e₁ : ℝ} (h0 : 0 < e₀) (h0' : e₀ ≤ 1) (h1 : 0 < e₁) (h1' : e₁ ≤ 1) (hs : e₀ + 3 * e₁ = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω), Near2 a b →
      |Lam P k M κ (sq' t) (sq' t') (fun τ => χ₀ τ ^ 2) (cond t b a) (cond t' b a) - Lam P k M κ (sq' t) (sq' t') (fun τ => c.eval τ ^ 2) (cond t b a) (cond t' b a)| ≤ K * (Ed P e₀ a b * Es P e₁ a b ^ 3) := by
  obtain ⟨m, h, lh, hm, hr, hc⟩ := exists_cut hχ c c0
  obtain ⟨K, hK, e⟩ := ten_est.{u} h0 h0' h1 h1' hs m.kr (fun i => cond ((![t, t, t', t'] : Fin 4 → Bool) i) cutr cut1) (cutp_ideal htt hk)
  refine ⟨K * 4, by positivity, fun Ω _ _ _ P _ _ a b n => ?_⟩
  have l1 : Lb fun τ => χ₀ τ ^ 2 := by simpa only [sq] using hχ.lb.mul hχ.lb
  have l2 : Lb fun τ => c.eval τ ^ 2 := Lb.of_cont (c.continuous.pow 2)
  rw [Lam_sub n k M κ _ _ l1 l2, ← Lam_congr k M κ _ _ hc, ← Lam_ten n lh hm hr]
  refine (Complex.abs_re_le_norm _).trans ((e Ω P (fun i => cond ((![t, t, t', t'] : Fin 4 → Bool) i) b a) fun i => ?_).trans ?_)
  · generalize (![t, t, t', t'] : Fin 4 → Bool) i = x
    cases x; exacts [n.pa, n.pb]
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (Nn_sum_le (n := 4) e₀ e₁ _ a b) hK
end P81
end Dodecagonal
