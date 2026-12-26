import Dodecagonal.Finite
import Dodecagonal.PerGeom

/-! # Theorem 1.2(a): fields with small periods are not ground states -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

/-! ### The dual lattice -/

/-- the wave vectors of functions with the periods `p₁`, `p₂` -/
def dualL (p₁ p₂ : ℂ) : AddSubgroup ℂ where
  carrier := {k | (∃ n : ℤ, ⟪k, p₁⟫_ℝ = 2 * Real.pi * n) ∧ ∃ n : ℤ, ⟪k, p₂⟫_ℝ = 2 * Real.pi * n}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro k l ⟨⟨n, hn⟩, m, hm⟩ ⟨⟨n', hn'⟩, m', hm'⟩
    exact ⟨⟨n + n', by rw [inner_add_left, hn, hn']; push_cast; ring⟩, ⟨m + m', by rw [inner_add_left, hm, hm']; push_cast; ring⟩⟩
  neg_mem' := by
    rintro k ⟨⟨n, hn⟩, m, hm⟩
    exact ⟨⟨-n, by rw [inner_neg_left, hn]; push_cast; ring⟩, ⟨-m, by rw [inner_neg_left, hm]; push_cast; ring⟩⟩

lemma inner_crs (k p : ℂ) : ⟪k, p⟫_ℝ = k.re * p.re + k.im * p.im := by
  rw [Complex.inner]; simp [Complex.mul_re]; ring

lemma dualL_lat {p₁ p₂ : ℂ} (hp : crs p₁ p₂ ≠ 0) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (h₁ : ‖p₁‖ ≤ ℓ) (h₂ : ‖p₂‖ ≤ ℓ) :
    DualLat (dualL p₁ p₂) ℓ := by
  have hpi := Real.pi_gt_three
  refine ⟨hℓ, ?_, 4 * Real.pi ^ 2 / |crs p₁ p₂|, ?_, ?_⟩
  · rintro k ⟨⟨n, hn⟩, m, hm⟩ hk
    have key : ∀ (p : ℂ) (j : ℤ), ‖p‖ ≤ ℓ → ⟪k, p⟫_ℝ = 2 * Real.pi * j → j ≠ 0 → 6 / ℓ ≤ ‖k‖ := by
      intro p j hp hj h0
      have h1 := abs_real_inner_le_norm k p
      have h2 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      rw [hj, abs_mul, abs_of_pos (by positivity)] at h1
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg k, norm_nonneg p]
    by_cases hn0 : n = 0
    · by_cases hm0 : m = 0
      · exfalso
        apply hk
        rw [hn0, inner_crs] at hn
        rw [hm0, inner_crs] at hm
        simp only [Int.cast_zero, mul_zero] at hn hm
        have e1 : k.re * crs p₁ p₂ = 0 := by unfold crs; linear_combination p₂.im * hn - p₁.im * hm
        have e2 : k.im * crs p₁ p₂ = 0 := by unfold crs; linear_combination p₁.re * hm - p₂.re * hn
        exact Complex.ext ((mul_eq_zero.1 e1).resolve_right hp) ((mul_eq_zero.1 e2).resolve_right hp)
      · exact key p₂ m h₂ hm hm0
    · exact key p₁ n h₁ hn hn0
  · have h0 : 0 < |crs p₁ p₂| := abs_pos.2 hp
    have h1 := crs_le p₁ p₂
    have h2 : |crs p₁ p₂| ≤ ℓ ^ 2 := by
      rw [pow_two]; exact h1.trans (mul_le_mul h₁ h₂ (norm_nonneg _) (by linarith))
    rw [div_le_div_iff₀ (by positivity) h0]
    have h3 : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith
    nlinarith [sq_nonneg ℓ, mul_le_mul_of_nonneg_right h3 (sq_nonneg ℓ)]
  · rintro k ⟨⟨n, hn⟩, m, hm⟩ l ⟨⟨n', hn'⟩, m', hm'⟩
    have e : crs k l * crs p₁ p₂ = 4 * Real.pi ^ 2 * (n * m' - m * n' : ℤ) := by
      rw [inner_crs] at hn hm hn' hm'
      have : crs k l * crs p₁ p₂ = (k.re * p₁.re + k.im * p₁.im) * (l.re * p₂.re + l.im * p₂.im)
          - (k.re * p₂.re + k.im * p₂.im) * (l.re * p₁.re + l.im * p₁.im) := by unfold crs; ring
      rw [this, hn, hm, hn', hm']; push_cast; ring
    rcases lt_or_gt_of_ne hp with h | h
    · refine ⟨-(n * m' - m * n'), ?_⟩
      rw [abs_of_neg h, eq_comm, mul_div_assoc', div_eq_iff (by linarith)]
      push_cast at e ⊢; linarith
    · refine ⟨n * m' - m * n', ?_⟩
      rw [abs_of_pos h, eq_comm, mul_div_assoc', div_eq_iff (by linarith)]
      push_cast at e ⊢; linarith

/-- counting lattice points -/
lemma lat_count {Λ : AddSubgroup ℂ} {ℓ : ℝ} (hΛ : DualLat Λ ℓ) :
    ∃ N : Finset ℂ, (∀ k, k ∈ N ↔ k ∈ Λ ∧ ‖k‖ ≤ 3) ∧ (N.card : ℝ) ≤ (7 * ℓ) ^ 2 := by
  classical
  have hl := hΛ.one_le
  have hl0 : 0 < ℓ := by linarith
  let g : ℂ → ℤ × ℤ := fun k => (⌊k.re * (ℓ / 4)⌋, ⌊k.im * (ℓ / 4)⌋)
  set m : ℕ := ⌈ℓ⌉₊ + 1 with hm
  have hmℓ : ℓ + 1 ≤ m := by rw [hm]; push_cast; linarith [Nat.le_ceil ℓ]
  have hmℓ' : (m : ℝ) ≤ ℓ + 2 := by rw [hm]; push_cast; linarith [Nat.ceil_lt_add_one hl0.le]
  let B : Finset (ℤ × ℤ) := Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m
  have h1 : ∀ x : ℝ, |x| ≤ 3 → ⌊x * (ℓ / 4)⌋ ∈ Finset.Icc (-(m : ℤ)) m := by
    intro x hx
    have := abs_le.1 hx
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast; nlinarith
    · have h2 : (⌊x * (ℓ / 4)⌋ : ℝ) ≤ m := (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast h2
  have hmaps : ∀ k, ‖k‖ ≤ 3 → g k ∈ B := fun k hk =>
    Finset.mem_product.2 ⟨h1 _ ((Complex.abs_re_le_norm k).trans hk), h1 _ ((Complex.abs_im_le_norm k).trans hk)⟩
  have hinj : ∀ k ∈ Λ, ∀ l ∈ Λ, g k = g l → k = l := by
    intro k hk l hl' h
    by_contra hne
    have h2 := hΛ.sep _ (Λ.sub_mem hk hl') (sub_ne_zero.2 hne)
    have f1 : ∀ x y : ℝ, ⌊x * (ℓ / 4)⌋ = ⌊y * (ℓ / 4)⌋ → (x - y) ^ 2 * ℓ ^ 2 < 16 := by
      intro x y h
      have := Int.abs_sub_lt_one_of_floor_eq_floor h
      rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < ℓ / 4)] at this
      have h3 : |x - y| * ℓ < 4 := by linarith
      calc (x - y) ^ 2 * ℓ ^ 2 = (|x - y| * ℓ) ^ 2 := by rw [mul_pow, sq_abs]
        _ < 4 ^ 2 := pow_lt_pow_left₀ h3 (by positivity) (by norm_num)
        _ = 16 := by norm_num
    have h3 := f1 _ _ (Prod.ext_iff.1 h).1
    have h4 := f1 _ _ (Prod.ext_iff.1 h).2
    have h5 : ‖k - l‖ ^ 2 * ℓ ^ 2 < 32 := by rw [normsq_eq, Complex.sub_re, Complex.sub_im]; linarith
    have h6 : 6 ≤ ‖k - l‖ * ℓ := by rwa [div_le_iff₀ hl0] at h2
    nlinarith [mul_nonneg (norm_nonneg (k - l)) hl0.le]
  have hfin : {k | k ∈ Λ ∧ ‖k‖ ≤ 3}.Finite := by
    refine Set.Finite.of_finite_image (f := g) ((B.finite_toSet).subset ?_) ?_
    · rintro _ ⟨k, hk, rfl⟩; exact hmaps k hk.2
    · intro k hk l hl' h; exact hinj k hk.1 l hl'.1 h
  refine ⟨hfin.toFinset, fun k => by rw [Set.Finite.mem_toFinset]; rfl, ?_⟩
  have h2 : hfin.toFinset.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hk; exact hmaps k hk.2
    · intro k hk l hl' h
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hk hl'; exact hinj k hk.1 l hl'.1 h
  have h3 : (B.card : ℝ) = (2 * m + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc]
    have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [this]; push_cast; ring
  calc (hfin.toFinset.card : ℝ) ≤ B.card := by exact_mod_cast h2
    _ = (2 * m + 1) ^ 2 := h3
    _ ≤ (7 * ℓ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- away from the circles the weight is bounded below -/
lemma Wsym_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 100) {k : ℂ} (h : ¬ nearK δ k) : δ ^ 2 / 2 ≤ Wsym k := by
  unfold nearK at h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hq := q_bds
  set s := ‖k‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg k
  have e : Wsym k = ((s - 1) * (s - q) * ((s + 1) * (s + q))) ^ 2 := by rw [Wsym, ← q_sq, ← hs]; ring
  have g : δ * 0.46 ≤ |(s - 1) * (s - q)| := by
    rw [abs_mul]
    have tri : 0.93 ≤ |s - 1| + |s - q| := by
      have := abs_sub (s - 1) (s - q)
      rw [show s - 1 - (s - q) = q - 1 by ring, abs_of_pos (by linarith)] at this
      linarith
    rcases le_total |s - 1| |s - q| with h | h
    · nlinarith [abs_nonneg (s - 1)]
    · nlinarith [abs_nonneg (s - q)]
  have g2 : 1.93 ≤ (s + 1) * (s + q) := by nlinarith
  have g3 : δ * 0.8 ≤ |(s - 1) * (s - q) * ((s + 1) * (s + q))| := by
    rw [abs_mul, abs_of_nonneg (a := (s + 1) * (s + q)) (by linarith)]
    nlinarith [abs_nonneg ((s - 1) * (s - q))]
  have := pow_le_pow_left₀ (by positivity) g3 2
  rw [sq_abs, ← e] at this
  nlinarith [sq_nonneg δ]

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

/-- `p` is a period of almost every sample function `x ↦ f (x +ᵥ ω)` -/
def HasPeriod (P : Measure Ω) (f : Ω → ℝ) (p : ℂ) : Prop := ∀ᵐ ω ∂P, f (p +ᵥ ω) = f ω

lemma HasPeriod.spec {p : ℂ} (hp : HasPeriod P f p) {μ : Measure ℂ} (hμ : IsSpectral P f μ) :
    ∀ᵐ k ∂μ, ∃ n : ℤ, ⟪k, p⟫_ℝ = 2 * Real.pi * n := by
  have := hμ.finite
  have h1 : charFun μ p = charFun μ 0 := by
    rw [hμ.corr, hμ.corr]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hp] with ω h
    rw [h, zero_vadd]
  have hi : Integrable (fun k : ℂ => Real.cos ⟪k, p⟫_ℝ) μ :=
    Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun k => Real.abs_cos_le_one _)
  have h2 : ∫ k, Real.cos ⟪k, p⟫_ℝ ∂μ = μ.real Set.univ := by
    have h3 := congrArg Complex.re h1
    rw [charFun_apply, charFun_zero, Complex.ofReal_re] at h3
    rw [← h3]
    have h4 : Integrable (fun k : ℂ => cexp ((⟪k, p⟫_ℝ : ℂ) * I)) μ :=
      Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun k => (Complex.norm_exp_ofReal_mul_I _).le)
    refine Eq.trans ?_ (integral_re h4)
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re]
  have h5 : ∫ k, (1 - Real.cos ⟪k, p⟫_ℝ) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) hi, h2]; simp
  have h6 := (integral_eq_zero_iff_of_nonneg (fun k => by simpa using Real.cos_le_one _) ((integrable_const _).sub hi)).1 h5
  filter_upwards [h6] with k hk
  have h7 : Real.cos ⟪k, p⟫_ℝ = 1 := by simp only [Pi.zero_apply, Pi.sub_apply] at hk; linarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h7
  exact ⟨n, by rw [← hn]; ring⟩

/-! ### Splitting off a small part -/

lemma pot_split (r v h M : ℝ) {lam : ℝ} (hl : 0 < lam) (hr : 0 ≤ r) (hM : |v| ≤ M) :
    r * v ^ 2 - v ^ 3 + v ^ 4 + 2 * r * (v * h) - (4 * M + 3) * (lam / 2 * v ^ 4 + 1 / (2 * lam) * h ^ 2) - 3 / 8 * h ^ 2
      ≤ r * (v + h) ^ 2 - (v + h) ^ 3 + (v + h) ^ 4 := by
  have h1 : 0 ≤ 6 * v ^ 2 + 4 * v * h + h ^ 2 - 3 * v - h + 3 / 8 := by
    nlinarith [sq_nonneg (h + 2 * v - 1 / 2), sq_nonneg (2 * v - 1 / 2)]
  have h2 : r * v ^ 2 - v ^ 3 + v ^ 4 + 2 * r * (v * h) + (4 * v ^ 3 - 3 * v ^ 2) * h - 3 / 8 * h ^ 2
      ≤ r * (v + h) ^ 2 - (v + h) ^ 3 + (v + h) ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg h) h1, mul_nonneg hr (sq_nonneg h)]
  have h3 : -((4 * M + 3) * (lam / 2 * v ^ 4 + 1 / (2 * lam) * h ^ 2)) ≤ (4 * v ^ 3 - 3 * v ^ 2) * h := by
    have a1 : v ^ 2 * |h| ≤ lam / 2 * v ^ 4 + 1 / (2 * lam) * h ^ 2 := by
      have e : lam / 2 * v ^ 4 + 1 / (2 * lam) * h ^ 2 - v ^ 2 * |h| = 1 / (2 * lam) * (lam * v ^ 2 - |h|) ^ 2 := by
        rw [sub_sq, sq_abs]; field_simp; ring
      have : 0 ≤ 1 / (2 * lam) * (lam * v ^ 2 - |h|) ^ 2 := by positivity
      linarith
    have a2 : |(4 * v ^ 3 - 3 * v ^ 2) * h| ≤ (4 * M + 3) * (v ^ 2 * |h|) := by
      rw [show (4 * v ^ 3 - 3 * v ^ 2) * h = (4 * v - 3) * (v ^ 2 * h) by ring, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg v)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]; norm_num; linarith
    have a3 := (abs_le.1 a2).1
    have a4 : 0 ≤ 4 * M + 3 := by linarith [abs_nonneg v]
    nlinarith [mul_le_mul_of_nonneg_left a1 a4]
  linarith

lemma energy_split {v : Ω → ℝ} (hf : MemLp f 4 P) (hv : MemLp v 4 P) {M r lam : ℝ} (hr : 0 ≤ r) (hl : 0 < lam)
    (hM : ∀ᵐ ω ∂P, |v ω| ≤ M) (ho : ∫ ω, v ω * (f ω - v ω) ∂P = 0) :
    energyF P r v - (4 * M + 3) * (lam / 2 * ∫ ω, v ω ^ 4 ∂P + 1 / (2 * lam) * ∫ ω, (f ω - v ω) ^ 2 ∂P)
      - 3 / 8 * ∫ ω, (f ω - v ω) ^ 2 ∂P ≤ energyF P r f := by
  have hh : MemLp (fun ω => f ω - v ω) 4 P := hf.sub hv
  have i1 : Integrable (fun ω => r * v ω ^ 2 - v ω ^ 3 + v ω ^ 4) P := (((int2 hv).const_mul r).sub (int3 hv)).add (int4 hv)
  have i2 : Integrable (fun ω => 2 * r * (v ω * (f ω - v ω))) P := by
    refine Integrable.const_mul ?_ _
    exact (memLp_mono (by norm_num) hv : MemLp v 2 P).integrable_mul (memLp_mono (by norm_num) hh : MemLp _ 2 P)
  have i3 : Integrable (fun ω => lam / 2 * v ω ^ 4 + 1 / (2 * lam) * (f ω - v ω) ^ 2) P :=
    ((int4 hv).const_mul _).add ((int2 hh).const_mul _)
  have i4 : Integrable (fun ω => 3 / 8 * (f ω - v ω) ^ 2) P := (int2 hh).const_mul _
  have e1 : ∫ ω, (r * v ω ^ 2 - v ω ^ 3 + v ω ^ 4 + 2 * r * (v ω * (f ω - v ω))
        - (4 * M + 3) * (lam / 2 * v ω ^ 4 + 1 / (2 * lam) * (f ω - v ω) ^ 2) - 3 / 8 * (f ω - v ω) ^ 2) ∂P
      = energyF P r v - (4 * M + 3) * (lam / 2 * ∫ ω, v ω ^ 4 ∂P + 1 / (2 * lam) * ∫ ω, (f ω - v ω) ^ 2 ∂P)
      - 3 / 8 * ∫ ω, (f ω - v ω) ^ 2 ∂P := by
    have a1 := integral_sub ((i1.add i2).sub (i3.const_mul (4 * M + 3))) i4
    have a2 := integral_sub (i1.add i2) (i3.const_mul (4 * M + 3))
    have a3 := integral_add i1 i2
    have a4 := integral_add ((int4 hv).const_mul (lam / 2)) ((int2 hh).const_mul (1 / (2 * lam)))
    simp only [Pi.add_apply, Pi.sub_apply] at a1 a2 a3 a4
    rw [a1, a2, a3, integral_const_mul (4 * M + 3), a4, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, ho, energyF]; ring
  rw [← e1]
  refine integral_mono_ae (((i1.add i2).sub (i3.const_mul (4 * M + 3))).sub i4) (((int2 hf).const_mul r).sub (int3 hf) |>.add (int4 hf)) ?_
  filter_upwards [hM] with ω h
  have := pot_split r (v ω) (f ω - v ω) M hl hr h
  rw [add_sub_cancel] at this
  exact this

/-! ### Finite parts of the spectrum -/

lemma at4_sum_self {N : Finset ℂ} {k : ℂ} (hk : k ∈ N) (F : Lp ℂ 4 P) [ErgodicVAdd ℂ Ω P] :
    at4 k (∑ l ∈ N, at4 l F) = at4 k F := by
  rw [at4_sum, Finset.sum_eq_single k]
  · rw [at4_at4, if_pos rfl]
  · intro l _ hl; rw [at4_at4, if_neg (Ne.symm hl)]
  · intro h; exact absurd hk h

lemma toL4_sub {g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) (hh : MemLp (fun ω => f ω - g ω) 4 P) :
    toL4 hh = toL4 hf - toL4 hg := by
  apply Lp.ext
  filter_upwards [toL4_coe hh, toL4_coe hf, toL4_coe hg, Lp.coeFn_sub (toL4 hf) (toL4 hg)] with ω h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3, Complex.ofReal_sub]

section ergodic
variable [ErgodicVAdd ℂ Ω P]

/-- the cubic moment of a real finite combination of atoms -/
lemma cubic_sum {F : Lp ℂ 4 P} {a : ℂ → ℂ} (ha : IsAmp F a) (N : Finset ℂ) {v : Ω → ℝ}
    (hv : ∀ᵐ ω ∂P, (v ω : ℂ) = ∑ k ∈ N, at4 k F ω) : ((∫ ω, v ω ^ 3 ∂P : ℝ) : ℂ) = M3 N a := by
  have h3 : ∀ k l m, Integrable (fun ω => at4 k F ω * at4 l F ω * at4 m F ω) P := fun k l m =>
    (((at4_isEig k F).mul (at4_isEig l F)).mul (at4_isEig m F)).integrable
  have e1 : ∀ᵐ ω ∂P, ((v ω ^ 3 : ℝ) : ℂ) = ∑ k ∈ N, ∑ l ∈ N, ∑ m ∈ N, at4 k F ω * at4 l F ω * at4 m F ω := by
    filter_upwards [hv] with ω h
    push_cast
    rw [h, pow_succ, pow_two, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
  rw [← integral_complex_ofReal, integral_congr_ae e1, M3,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => h3 k l m]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => h3 k l m]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun m _ => h3 k l m]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · exact (ha.three k l m h).symm
  · exact (((at4_isEig k F).mul (at4_isEig l F)).mul (at4_isEig m F)).integral_zero h

/-- the part of a field with wave vectors in a finite set -/
theorem finite_part (hf : MemLp f 4 P) {N : Finset ℂ} (hN : ∀ k ∈ N, -k ∈ N) : ∃ (v : Ω → ℝ) (a : ℂ → ℂ),
    (∀ k, a (-k) = (starRingEnd ℂ) (a k)) ∧ MemLp v 4 P ∧ (∀ᵐ ω ∂P, |v ω| ≤ ∑ k ∈ N, ‖a k‖) ∧
    ∫ ω, v ω ^ 2 ∂P = M2 N a ∧ ∫ ω, v ω ^ 3 ∂P = (M3 N a).re ∧ ∫ ω, v ω ^ 4 ∂P = (M4 N a).re ∧
    ∫ ω, v ω * (f ω - v ω) ∂P = 0 ∧ ∫ ω, (f ω - v ω) ^ 2 ∂P = (specF (toL4 hf)).real (N : Set ℂ)ᶜ ∧ M2 N a ≤ ∫ ω, f ω ^ 2 ∂P := by
  set F := toL4 hf with hF
  obtain ⟨ω₀, hω₀⟩ := (ae_isAmp F).exists
  set a := ampl F ω₀ with ha
  have hreal : star F = F := toL4_real hf
  set u : Lp ℂ 4 P := ∑ k ∈ N, at4 k F with hu
  have hstar : star u = u := by
    rw [hu, star4_sum]
    refine Finset.sum_nbij' (fun k => -k) (fun k => -k) hN hN (fun k _ => neg_neg k) (fun k _ => neg_neg k) fun k _ => ?_
    conv_rhs => rw [← hreal, at4_star]
  obtain ⟨v, hvdef⟩ : ∃ v : Ω → ℝ, v = fun ω => (u ω).re := ⟨_, rfl⟩
  have hvu : ∀ᵐ ω ∂P, (v ω : ℂ) = u ω := by
    filter_upwards [star_coe u] with ω h
    rw [hstar] at h
    rw [hvdef]; exact (Complex.conj_eq_iff_re.1 h.symm)
  have hvs : ∀ᵐ ω ∂P, (v ω : ℂ) = ∑ k ∈ N, at4 k F ω := by
    filter_upwards [hvu, sum_coe N fun k => at4 k F] with ω h1 h2
    rw [h1, h2]
  have hv4 : MemLp v 4 P := by rw [hvdef]; exact (Lp.memLp u).re
  have hv : toL4 hv4 = u := by
    apply Lp.ext; filter_upwards [toL4_coe hv4, hvu] with ω h1 h2; rw [h1, h2]
  have hiu : incl P u = ∑ k ∈ N, (R2 P).atom k (incl P F) := by
    rw [hu, map_sum]; exact Finset.sum_congr rfl fun k _ => incl_at4 k F
  have hm2 : M2 N a = ∑ k ∈ N, ‖(R2 P).atom k (incl P F)‖ ^ 2 := by
    rw [ha, M2_ampl hω₀]; exact Finset.sum_congr rfl fun k _ => by rw [incl_at4]
  -- Pythagoras
  have pyth1 : ‖incl P F - incl P u‖ ^ 2 = ‖incl P F‖ ^ 2 - M2 N a := by rw [hiu, hm2]; exact (R2 P).norm_sub_atoms N _
  have pyth2 : ‖incl P u‖ ^ 2 = M2 N a := by
    have h1 := (R2 P).norm_sub_atoms N (incl P u)
    have h2 : ∀ k ∈ N, (R2 P).atom k (incl P u) = (R2 P).atom k (incl P F) := by
      intro k hk
      rw [← incl_at4, ← incl_at4, hu, at4_sum_self hk]
    have h3 : ∑ k ∈ N, ‖(R2 P).atom k (incl P u)‖ ^ 2 = M2 N a := by
      rw [hm2]; exact Finset.sum_congr rfl fun k hk => by rw [h2 k hk]
    rw [h3, Finset.sum_congr rfl h2, ← hiu, sub_self, norm_zero] at h1
    linarith
  have hfv : ∫ ω, (f ω - v ω) ^ 2 ∂P = ‖incl P F - incl P u‖ ^ 2 := by
    have hh : MemLp (fun ω => f ω - v ω) 4 P := hf.sub hv4
    have e : toL4 hh = F - u := (toL4_sub hf hv4 hh).trans (by rw [hv])
    rw [← m2_eq hh, e, map_sub]
  have i2 : ∫ ω, v ω ^ 2 ∂P = M2 N a := by rw [← m2_eq hv4, hv, pyth2]
  have if2 : ∫ ω, f ω ^ 2 ∂P = ‖incl P F‖ ^ 2 := (m2_eq hf).symm
  refine ⟨v, a, hω₀.conj hreal, hv4, ?_, i2, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∀ᵐ ω ∂P, ∀ k ∈ N, ‖at4 k F ω‖ = ‖a k‖ := by
      refine (ae_ball_iff N.countable_toSet).2 fun k _ => ?_
      filter_upwards [eig_norm_const (incl_eig.2 (at4_mem k F)), incl_coe (at4 k F)] with ω h2 h3
      rw [← h3, h2, ← hω₀.norm]
    filter_upwards [hvs, h1] with ω h2 h3
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h2]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (h3 k hk).le)
  · have := congrArg Complex.re (cubic_sum hω₀ N hvs); rwa [Complex.ofReal_re] at this
  · have h1 := quartic_sum hω₀ N (fun _ => 1) (by simpa [← hu] using hstar)
    simp only [Complex.ofReal_one, one_smul, one_mul] at h1
    rw [← h1, ← m4_eq hv4, hv]
  · have hh : MemLp (fun ω => f ω - v ω) 4 P := hf.sub hv4
    have h1 : ∫ ω, f ω ^ 2 ∂P = ∫ ω, v ω ^ 2 ∂P + 2 * ∫ ω, v ω * (f ω - v ω) ∂P + ∫ ω, (f ω - v ω) ^ 2 ∂P := by
      have ix : Integrable (fun ω => v ω * (f ω - v ω)) P :=
        (memLp_mono (by norm_num) hv4 : MemLp v 2 P).integrable_mul (memLp_mono (by norm_num) hh : MemLp _ 2 P)
      have e1 : ∫ ω, f ω ^ 2 ∂P = ∫ ω, (v ω ^ 2 + 2 * (v ω * (f ω - v ω)) + (f ω - v ω) ^ 2) ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
      have e2 : ∫ ω, (v ω ^ 2 + 2 * (v ω * (f ω - v ω)) + (f ω - v ω) ^ 2) ∂P
          = ∫ ω, (v ω ^ 2 + 2 * (v ω * (f ω - v ω))) ∂P + ∫ ω, (f ω - v ω) ^ 2 ∂P :=
        integral_add ((int2 hv4).add (ix.const_mul 2)) (int2 hh)
      have e3 : ∫ ω, (v ω ^ 2 + 2 * (v ω * (f ω - v ω))) ∂P = ∫ ω, v ω ^ 2 ∂P + ∫ ω, 2 * (v ω * (f ω - v ω)) ∂P :=
        integral_add (int2 hv4) (ix.const_mul 2)
      rw [e1, e2, e3, integral_const_mul]
    rw [if2, i2, hfv, pyth1] at h1; linarith
  · have : IsFiniteMeasure (specF F) := inferInstance
    rw [hfv, pyth1, hm2, measureReal_compl N.measurableSet, specF, (R2 P).spec_univ]
    congr 1
    rw [← sum_measureReal_singleton]
    exact Finset.sum_congr rfl fun k _ => (R2 P).norm_atom_sq k _
  · rw [if2]; have := sq_nonneg ‖incl P F - incl P u‖; linarith

set_option maxHeartbeats 1000000 in
/-- **Theorem 1.2(a).** If almost all samples of the field have two independent periods of length at most `ℓ`, and
`C ≥ K ℓ¹⁰/e(r)²`, then `E_{r,C}(φ) > e(r)`. -/
theorem theorem_1_2_a (hf : MemLp f 4 P) {p₁ p₂ : ℂ} (hp : crs p₁ p₂ ≠ 0) (h₁ : HasPeriod P f p₁) (h₂ : HasPeriod P f p₂)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hl₁ : ‖p₁‖ ≤ ℓ) (hl₂ : ‖p₂‖ ≤ ℓ) {t : ℝ} (ht : 4 / 141 < t) (ht' : t ≤ 5 / 141) {C : ℝ}
    (hC : 10 ^ 14 * ℓ ^ 10 / eOf t ^ 2 ≤ C) : (eOf t : EReal) < energyC P (rOf t) C f := by
  classical
  by_contra hcon
  push Not at hcon
  have he := eOf_neg ht
  have hr : 10 / 141 ≤ rOf t := by unfold rOf; nlinarith
  set r := rOf t with hrdef
  set η := -eOf t with hη
  have hη0 : 0 < η := by linarith
  have hη1 : η ≤ 1 / 100 := by rw [hη, eOf]; nlinarith [pow_pos (by linarith : 0 < t) 3, pow_le_pow_left₀ (by linarith : 0 ≤ t) ht' 3]
  have hC0 : 0 < C := lt_of_lt_of_le (by rw [show eOf t ^ 2 = η ^ 2 by rw [hη]; ring]; positivity) hC
  have hle0 : energyC P r C f ≤ (0 : ℝ) := hcon.trans (EReal.coe_le_coe_iff.2 he.le)
  have hE : energyF P r f ≤ eOf t := EReal.coe_le_coe_iff.1 ((energyF_le_energyC r C).trans hcon)
  have hm2f := m2_lt_one hf (by linarith) (hE.trans he.le)
  have hel := elast_le hf (by linarith) hC0 hle0
  rw [elast, spm_eq hf] at hel
  set μ := specF (toL4 hf) with hμ
  have hΛ := dualL_lat hp hℓ hl₁ hl₂
  have hsupp : ∀ᵐ k ∂μ, k ∈ dualL p₁ p₂ := by
    filter_upwards [h₁.spec (isSpectral_specF hf), h₂.spec (isSpectral_specF hf)] with k g1 g2 using ⟨g1, g2⟩
  -- the lattice points near the circles
  set δ : ℝ := 1 / (100000 * ℓ ^ 4) with hδ
  have hl4 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 100000 := by rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨N₀, hN₀, hcard⟩ := lat_count hΛ
  set N := N₀.filter (nearK δ) with hN
  have hNmem : ∀ k, k ∈ N ↔ k ∈ dualL p₁ p₂ ∧ nearK δ k := by
    intro k
    rw [hN, Finset.mem_filter, hN₀]
    constructor
    · rintro ⟨⟨a1, _⟩, a2⟩; exact ⟨a1, a2⟩
    · rintro ⟨a1, a2⟩
      refine ⟨⟨a1, ?_⟩, a2⟩
      have hq := q_bds
      rcases a2 with a2 | a2
      · have := (abs_lt.1 a2).2; linarith
      · have := (abs_lt.1 a2).2; linarith
  have hneg : ∀ k ∈ N, -k ∈ N := by
    intro k hk
    rw [hNmem] at hk ⊢
    refine ⟨(dualL p₁ p₂).neg_mem hk.1, ?_⟩
    unfold nearK; rw [norm_neg]; exact hk.2
  have hT : TriadSet N := by
    refine triadSet (ε := 5 * δ) hΛ ?_ (by positivity) (fun k hk => ?_) hneg
    · rw [hδ]; apply le_of_eq; field_simp; norm_num
    · rw [hNmem] at hk
      exact ⟨hk.1, hk.2.radN (by linarith)⟩
  obtain ⟨v, a, ha, hv4, hvb, i2, i3, i4, io, ih, hm⟩ := finite_part hf hneg
  set V := ∑ k ∈ N, ‖a k‖ with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hV7 : V ≤ 7 * ℓ := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq N (fun _ => (1 : ℝ)) fun k => ‖a k‖
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : (N.card : ℝ) ≤ (7 * ℓ) ^ 2 := le_trans (by exact_mod_cast Finset.card_filter_le _ _) hcard
    have h3 : ∑ k ∈ N, ‖a k‖ ^ 2 ≤ 1 := hm.trans hm2f
    have h4 : 0 ≤ ∑ k ∈ N, ‖a k‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have h5 : V ^ 2 ≤ (7 * ℓ) ^ 2 := h1.trans (by nlinarith)
    exact (pow_le_pow_iff_left₀ hV0 (by positivity) two_ne_zero).1 h5
  -- the remainder is small
  set lam := η / (50 * ℓ) with hlam
  have hlam0 : 0 < lam := by positivity
  have hH : ∫ ω, (f ω - v ω) ^ 2 ∂P ≤ lam ^ 2 := by
    rw [ih]
    have h1 : μ (N : Set ℂ)ᶜ ≤ μ {k | ENNReal.ofReal (δ ^ 2 / 2) ≤ ENNReal.ofReal (Wsym k)} := by
      refine measure_mono_ae ?_
      filter_upwards [hsupp] with k hk hkN
      refine ENNReal.ofReal_le_ofReal (Wsym_ge hδ0 (by linarith) fun h => hkN ?_)
      exact (hNmem k).2 ⟨hk, h⟩
    have h2 := (mul_meas_ge_le_lintegral₀ (μ := μ) (f := fun k => ENNReal.ofReal (Wsym k))
      Wsym_continuous.measurable.ennreal_ofReal.aemeasurable (ENNReal.ofReal (δ ^ 2 / 2))).trans hel
    have h3 : ENNReal.ofReal (δ ^ 2 / 2) * μ (N : Set ℂ)ᶜ ≤ ENNReal.ofReal (1 / C) := le_trans (by gcongr) h2
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h4
    change δ ^ 2 / 2 * μ.real (N : Set ℂ)ᶜ ≤ 1 / C at h4
    have h5 : 1 / C ≤ δ ^ 2 / 2 * lam ^ 2 := by
      have e1 : δ ^ 2 / 2 * lam ^ 2 = η ^ 2 / (5 * 10 ^ 13 * ℓ ^ 10) := by rw [hδ, hlam]; field_simp; norm_num
      rw [e1, div_le_div_iff₀ hC0 (by positivity)]
      rw [show eOf t ^ 2 = η ^ 2 by rw [hη]; ring, div_le_iff₀ (by positivity)] at hC
      have : 0 ≤ ℓ ^ 10 := by positivity
      linarith
    exact le_of_mul_le_mul_left (h4.trans h5) (by positivity)
  have hH0 : 0 ≤ ∫ ω, (f ω - v ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hsplit := energy_split (r := r) (lam := lam) hf hv4 (by linarith) hlam0 hvb io
  have h3 := m3_sq_le hT ha
  rw [← i2, ← i3, ← i4] at h3
  rw [energyF_eq hv4] at hsplit
  set m2 := ∫ ω, v ω ^ 2 ∂P
  set m3 := ∫ ω, v ω ^ 3 ∂P
  set m4 := ∫ ω, v ω ^ 4 ∂P
  set H := ∫ ω, (f ω - v ω) ^ 2 ∂P
  have m20 : 0 ≤ m2 := integral_nonneg fun _ => sq_nonneg _
  have m40 : 0 ≤ m4 := integral_nonneg fun _ => by positivity
  have m21 : m2 ≤ 1 := by rw [i2]; exact hm.trans hm2f
  -- scalar estimate
  set κ := (4 * V + 3) * lam / 2 with hκ
  have hκ1 : κ ≤ 31 / 100 * η := by
    have h1 : 4 * V + 3 ≤ 31 * ℓ := by linarith
    have h2 : (4 * V + 3) * lam ≤ 31 * ℓ * lam := mul_le_mul_of_nonneg_right h1 hlam0.le
    have h3 : 31 * ℓ * lam = 31 / 50 * η := by rw [hlam]; field_simp
    rw [hκ]; linarith
  have hκ0 : 0 ≤ κ := by positivity
  have t1 : (4 * V + 3) * (lam / 2 * m4 + 1 / (2 * lam) * H) ≤ κ * m4 + κ := by
    have h1 : 1 / (2 * lam) * H ≤ lam / 2 := by
      calc 1 / (2 * lam) * H ≤ 1 / (2 * lam) * lam ^ 2 := mul_le_mul_of_nonneg_left hH (by positivity)
        _ = lam / 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 4 * V + 3)
    rw [hκ]; linarith
  have t2 : 3 / 8 * H ≤ κ := by
    have h1 : lam ≤ 1 := by
      rw [hlam, div_le_one (by positivity)]; linarith
    have h2 : lam ^ 2 ≤ lam := by nlinarith
    have h3 : 3 * lam ≤ (4 * V + 3) * lam := mul_le_mul_of_nonneg_right (by linarith) hlam0.le
    rw [hκ]; linarith
  -- `|m₃| ≤ (10/141) m₂ (1 + 2κ) + (1 - κ) m₄`
  have t3 : m3 ≤ 10 / 141 * (1 + 2 * κ) * m2 + (1 - κ) * m4 := by
    have hx : 0 ≤ 10 / 141 * (1 + 2 * κ) * m2 := by positivity
    have hy : 0 ≤ (1 - κ) * m4 := mul_nonneg (by linarith) m40
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (add_nonneg hx hy))
    have h1 : 1 ≤ (1 + 2 * κ) * (1 - κ) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg m20 m40)
    nlinarith [sq_nonneg (10 / 141 * (1 + 2 * κ) * m2 - (1 - κ) * m4)]
  have hrm : 10 / 141 * m2 ≤ r * m2 := mul_le_mul_of_nonneg_right hr m20
  nlinarith

end ergodic

end Dodecagonal
