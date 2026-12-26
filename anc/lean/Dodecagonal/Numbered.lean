import Dodecagonal.Main
import Dodecagonal.OneMain
import Dodecagonal.Periodic
import Dodecagonal.OneStarThm
import Dodecagonal.Star
import Dodecagonal.Rigid
import Dodecagonal.Upper

/-! # The remaining numbered statements of the paper in their literal form

Lemma 2.1, Theorem 5.1, Corollary 5.2, Proposition 6.1, Lemma 7.1, Lemma 9.2, Proposition 9.3. -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex
open scoped InnerProductSpace ENNReal

/-! ### Lemma 2.1 -/

/-- **Lemma 2.1.** (i) An element of `ℤ[ζ]` of modulus `1` or `q` belongs to `D`. (ii) A zero-sum triple in `K` lies in one star.
(iii) If three vectors of a zero-sum quadruple in `K` lie in one star, then so does the fourth. -/
theorem lemma_2_1 : (∀ v : IV, ‖toC v‖ = 1 ∨ ‖toC v‖ = q → ∃ i, Dc i = toC v)
    ∧ (∀ k₁ ∈ Kset, ∀ k₂ ∈ Kset, ∀ k₃ ∈ Kset, k₁ + k₂ + k₃ = 0 → ∃ w : ℂ, ‖w‖ = 1 ∧ k₁ ∈ starPts w ∧ k₂ ∈ starPts w ∧ k₃ ∈ starPts w)
    ∧ (∀ w : ℂ, ‖w‖ = 1 → ∀ k₁ ∈ Kset, ∀ k₂ ∈ Kset, ∀ k₃ ∈ Kset, ∀ k₄ ∈ Kset, k₁ + k₂ + k₃ + k₄ = 0 →
        k₁ ∈ starPts w → k₂ ∈ starPts w → k₃ ∈ starPts w → k₄ ∈ starPts w) := by
  refine ⟨fun v h => rigid_i h, fun k₁ h1 k₂ h2 k₃ h3 h => ?_, fun w hw k₁ h1 k₂ h2 k₃ h3 k₄ h4 h s1 s2 s3 => ?_⟩
  · obtain ⟨u, hu, e⟩ := exists_star h1
    obtain ⟨a, b⟩ := rigid_ii h1 h2 h3 h
    exact ⟨u, hu, (mem_starPts hu).2 ⟨h1, e⟩, (mem_starPts hu).2 ⟨h2, a.trans e⟩, (mem_starPts hu).2 ⟨h3, b.trans e⟩⟩
  · rw [mem_starPts hw] at s1 s2 s3 ⊢
    exact ⟨h4, (rigid_iii h1 h2 h3 h4 h (s2.2.trans s1.2.symm) (s3.2.trans s1.2.symm)).trans s1.2⟩

/-! ### Theorem 5.1 and Corollary 5.2 -/

/-- **Theorem 5.1.** For `t ∈ [4/141, 5/141]` the polynomial `P_t` in the amplitudes `a_d`, `a_{-d} = conj a_d`, is nonnegative; for `t > 4/141` it vanishes exactly at the
characters `a_d = e^{iλ(d)}`, and for `t = 4/141` exactly at `0` and the characters. -/
theorem theorem_5_1 {a : Fin 24 → ℂ} (ha : ∀ i, a (negI i) = (starRingEnd ℂ) (a i)) {t : ℝ} (h4 : 4 / 141 ≤ t) (h5 : t ≤ 5 / 141) :
    0 ≤ OneStar.Pt t a ∧ (4 / 141 < t → (OneStar.Pt t a = 0 ↔ OneStar.IsChar a)) ∧ (t = 4 / 141 → (OneStar.Pt t a = 0 ↔ (∀ i, a i = 0) ∨ OneStar.IsChar a)) :=
  ⟨OneStar.Pt_nonneg ha h4 h5, fun h => OneStar.Pt_eq_zero_iff ha h h5, fun h => by rw [h]; exact OneStar.Pt4_eq_zero_iff ha⟩

/-- **Corollary 5.2.** A trigonometric polynomial on one star satisfies `E_{16/141} ≥ 0` and `m₃² ≤ (64/141) m₂ m₄`. -/
theorem corollary_5_2 {a : ℂ → ℂ} {w : ℂ} (hw : ‖w‖ = 1) (hc : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) :
    0 ≤ energy (16 / 141) (starPts w) a ∧ (M3 (starPts w) a).re ^ 2 ≤ 64 / 141 * M2 (starPts w) a * (M4 (starPts w) a).re :=
  ⟨by have := energy_star_ge' hw hc (16 / 141); simpa using this, star_m3_sq hw hc⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

/-! ### Proposition 6.1 -/

lemma SharpField.smul (hs : SharpField P f) (c : ℝ) : SharpField P fun ω => c * f ω := by
  obtain ⟨μ, h1, h2⟩ := hs
  have := h1.finite
  refine ⟨ENNReal.ofReal (c ^ 2) • μ, ⟨μ.smul_finite ENNReal.ofReal_ne_top, fun x => ?_⟩, Measure.ae_smul_measure h2 _⟩
  have h3 : ∫ ω, c * f ω * (c * f (x +ᵥ ω)) ∂P = c ^ 2 * ∫ ω, f ω * f (x +ᵥ ω) ∂P := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  rw [h3, ofReal_mul, ← h1.corr x, charFun_apply, charFun_apply, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  exact Complex.real_smul

lemma energyF_smul (hf : MemLp f 4 P) (r c : ℝ) :
    energyF P r (fun ω => c * f ω) = r * (∫ ω, f ω ^ 2 ∂P) * c ^ 2 - (∫ ω, f ω ^ 3 ∂P) * c ^ 3 + (∫ ω, f ω ^ 4 ∂P) * c ^ 4 := by
  have s : ∀ n : ℕ, ∫ ω, (c * f ω) ^ n ∂P = c ^ n * ∫ ω, f ω ^ n ∂P := fun n => by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω => mul_pow _ _ _)
  rw [energyF_eq (hf.const_mul c), s, s, s]; ring

/-- **Proposition 6.1.** Every field with `Lφ = 0` satisfies `m₃² ≤ (64/141) m₂ m₄`; for an ergodic field equality holds only if `φ = 0` or `φ` is a multiple of a dodecagonal
quasicrystal. -/
theorem proposition_6_1 (hf : MemLp f 4 P) (hs : SharpField P f) :
    (∫ ω, f ω ^ 3 ∂P) ^ 2 ≤ 64 / 141 * (∫ ω, f ω ^ 2 ∂P) * ∫ ω, f ω ^ 4 ∂P ∧
    (ErgodicVAdd ℂ Ω P → (∫ ω, f ω ^ 3 ∂P) ^ 2 = 64 / 141 * (∫ ω, f ω ^ 2 ∂P) * ∫ ω, f ω ^ 4 ∂P →
      f =ᵐ[P] 0 ∨ ∃ c : ℝ, c ≠ 0 ∧ IsQCField P (4 / 141) fun ω => c * f ω) := by
  have key : ∀ c : ℝ, 0 ≤ 16 / 141 * (∫ ω, f ω ^ 2 ∂P) * c ^ 2 - (∫ ω, f ω ^ 3 ∂P) * c ^ 3 + (∫ ω, f ω ^ 4 ∂P) * c ^ 4 := fun c => by
    rw [← energyF_smul hf]; exact (theorem_1_1_b (hf.const_mul c) (hs.smul c)).1
  have h2 : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h4 : (∫ ω, f ω ^ 2 ∂P) ^ 2 ≤ ∫ ω, f ω ^ 4 ∂P := m2_sq_le hf
  have z : (∫ ω, f ω ^ 2 ∂P) = 0 → f =ᵐ[P] 0 := fun h => by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (f ω)) (int2 hf)).1 h] with ω h; simpa using h
  constructor
  · rcases h2.eq_or_lt with h0 | h0
    · have e : ∫ ω, f ω ^ 3 ∂P = 0 := by
        rw [integral_congr_ae ((z h0.symm).mono fun ω h => show f ω ^ 3 = 0 by rw [h]; simp)]; simp
      rw [e, ← h0]; simp
    · generalize (∫ ω, f ω ^ 2 ∂P) = A at *
      generalize (∫ ω, f ω ^ 3 ∂P) = B at *
      generalize (∫ ω, f ω ^ 4 ∂P) = C at *
      have hC : 0 < C := lt_of_lt_of_le (by positivity) h4
      by_contra hc
      push Not at hc
      have hB : B ≠ 0 := by rintro rfl; have := mul_pos h0 hC; nlinarith
      have h := key (B / (2 * C))
      have e : 16 / 141 * A * (B / (2 * C)) ^ 2 - B * (B / (2 * C)) ^ 3 + C * (B / (2 * C)) ^ 4 = (B / (2 * C)) ^ 2 * (64 / 141 * A * C - B ^ 2) / (4 * C) := by field_simp; ring
      rw [e] at h
      have h7 : (B / (2 * C)) ^ 2 * (64 / 141 * A * C - B ^ 2) / (4 * C) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)
      linarith
  · intro he h
    rcases h2.eq_or_lt with h0 | h0
    · exact Or.inl (z h0.symm)
    · have hC : 0 < ∫ ω, f ω ^ 4 ∂P := lt_of_lt_of_le (by positivity) h4
      have hB : (∫ ω, f ω ^ 3 ∂P) ≠ 0 := by
        intro h3; rw [h3] at h; have := mul_pos h0 hC; nlinarith
      set c := (∫ ω, f ω ^ 3 ∂P) / (2 * ∫ ω, f ω ^ 4 ∂P) with hc
      have hc0 : c ≠ 0 := div_ne_zero hB (by positivity)
      have e : energyF P (16 / 141) (fun ω => c * f ω) = 0 := by
        rw [energyF_smul hf, hc]
        generalize (∫ ω, f ω ^ 2 ∂P) = A at *
        generalize (∫ ω, f ω ^ 3 ∂P) = B at *
        generalize (∫ ω, f ω ^ 4 ∂P) = C at *
        have e : 16 / 141 * A * (B / (2 * C)) ^ 2 - B * (B / (2 * C)) ^ 3 + C * (B / (2 * C)) ^ 4 = (B / (2 * C)) ^ 2 * (64 / 141 * A * C - B ^ 2) / (4 * C) := by field_simp; ring
        rw [e, h]; simp
      rcases (theorem_1_1_b_ergodic (hf.const_mul c) (hs.smul c)).1 e with h7 | h7
      · left; filter_upwards [h7] with ω h8; exact (mul_eq_zero.1 h8).resolve_left hc0
      · exact Or.inr ⟨c, hc0, h7⟩

/-! ### Lemma 7.1 -/

/-- the function `g(M) = rM + min(3/2 M², 5/2 M² - √(2/3) M^{3/2})` of Lemma 7.1 -/
noncomputable def gHex (r M : ℝ) : ℝ := r * M + min (3 / 2 * M ^ 2) (5 / 2 * M ^ 2 - √(2 / 3) * (M * √M))

lemma gHex_eq (r : ℝ) {M : ℝ} (hM : 0 ≤ M) : gHex r M = gs r (√(M / 6)) ∧ (3 / 2 * M ^ 2 < 5 / 2 * M ^ 2 - √(2 / 3) * (M * √M) ↔ 1 / 3 < √(M / 6)) ∧
    (5 / 2 * M ^ 2 - √(2 / 3) * (M * √M) < 3 / 2 * M ^ 2 ↔ 0 < √(M / 6) ∧ √(M / 6) < 1 / 3) := by
  set s := √(M / 6) with hs
  have h0 : 0 ≤ s := Real.sqrt_nonneg _
  have h1 : M = 6 * s ^ 2 := by rw [hs, Real.sq_sqrt (by positivity)]; ring
  have h2 : √(2 / 3) * √M = 2 * s := by
    rw [← Real.sqrt_mul (by norm_num), h1, show 2 / 3 * (6 * s ^ 2) = (2 * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h3 : √(2 / 3) * (M * √M) = 12 * s ^ 3 := by rw [mul_left_comm, h2, h1]; ring
  have a1 : 3 / 2 * M ^ 2 = 54 * s ^ 4 := by rw [h1]; ring
  have a2 : 5 / 2 * M ^ 2 - √(2 / 3) * (M * √M) = 90 * s ^ 4 - 12 * s ^ 3 := by rw [h3, h1]; ring
  have d : 90 * s ^ 4 - 12 * s ^ 3 - 54 * s ^ 4 = 36 * s ^ 3 * (s - 1 / 3) := by ring
  have s3 : 0 ≤ s ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [gHex, a1, a2]
    rcases le_total s (1 / 3) with h | h
    · rw [gs_small h, min_eq_right (by nlinarith [mul_nonneg s3 (sub_nonneg.2 h)]), h1]; ring
    · rw [gs_large h, min_eq_left (by nlinarith [mul_nonneg s3 (sub_nonneg.2 h)]), h1]; ring
  · rw [a1, a2]
    constructor
    · intro h; by_contra hc; push Not at hc
      nlinarith [mul_nonneg s3 (sub_nonneg.2 hc)]
    · intro h; have := mul_pos (pow_pos (by linarith : 0 < s) 3) (sub_pos.2 h); nlinarith
  · rw [a1, a2]
    constructor
    · intro h
      refine ⟨lt_of_le_of_ne h0 fun h7 => ?_, ?_⟩
      · rw [← h7] at h; norm_num at h
      · by_contra hc; push Not at hc
        nlinarith [mul_nonneg s3 (sub_nonneg.2 hc)]
    · rintro ⟨h7, h⟩; have := mul_pos (pow_pos h7 3) (sub_pos.2 h); nlinarith

/-- **Lemma 7.1**, for every ergodic field with `(Δ+1)φ = 0`, not only for fields on one hexagon: `E_r ≥ g(M)`, `M = m₂`. If the first term in the minimum is smaller,
equality holds only for stripes `2A cos(w·(x-x₀))`, `A² = M/2`; if the second is smaller, only for hexagons with amplitude `√(M/6)`. -/
theorem lemma_7_1 [ErgodicVAdd ℂ Ω P] (hf : MemLp f 4 P) (hc : CircleField P f) (r : ℝ) {M : ℝ} (hM : ∫ ω, f ω ^ 2 ∂P = M) :
    gHex r M ≤ energyF P r f ∧
    (3 / 2 * M ^ 2 < 5 / 2 * M ^ 2 - √(2 / 3) * (M * √M) → energyF P r f = gHex r M → ∀ᵐ ω ∂P, IsStripe (√(M / 2)) fun x => f (x +ᵥ ω)) ∧
    (5 / 2 * M ^ 2 - √(2 / 3) * (M * √M) < 3 / 2 * M ^ 2 → energyF P r f = gHex r M → ∀ᵐ ω ∂P, IsHex (√(M / 6)) fun x => f (x +ᵥ ω)) := by
  have h0 : 0 ≤ M := by rw [← hM]; exact integral_nonneg fun ω => sq_nonneg _
  obtain ⟨g1, g2, g3⟩ := gHex_eq r h0
  obtain ⟨h1, h2⟩ := circle_ergodic hf hc r
  rw [hM] at h1 h2
  rw [g1, g2, g3]
  refine ⟨h1, fun h he => ?_, fun h he => (h2 he h.1).1 h.2⟩
  have := (h2 he (by linarith)).2 h
  rwa [← Real.sqrt_mul (by norm_num), show 3 * (M / 6) = M / 2 by ring] at this
end

/-! ### Lemma 9.2 -/

/-- the `3 × 3` minors of three integer vectors -/
def minors (a b c : IV) : ℤ × ℤ × ℤ × ℤ :=
  let d := fun x1 x2 x3 y1 y2 y3 z1 z2 z3 : ℤ => x1 * (y2 * z3 - y3 * z2) - x2 * (y1 * z3 - y3 * z1) + x3 * (y1 * z2 - y2 * z1)
  (d a.1 a.2.1 a.2.2.1 b.1 b.2.1 b.2.2.1 c.1 c.2.1 c.2.2.1, d a.1 a.2.1 a.2.2.2 b.1 b.2.1 b.2.2.2 c.1 c.2.1 c.2.2.2,
    d a.1 a.2.2.1 a.2.2.2 b.1 b.2.2.1 b.2.2.2 c.1 c.2.2.1 c.2.2.2, d a.2.1 a.2.2.1 a.2.2.2 b.2.1 b.2.2.1 b.2.2.2 c.2.1 c.2.2.1 c.2.2.2)

/-- the indices of the elements of `D` in the plane spanned by `d_i`, `d_j` -/
def planeI (i j : Fin 24) : Finset (Fin 24) := Finset.univ.filter fun k => minors (Dvec i) (Dvec j) (Dvec k) = 0

lemma plane_check : ∀ i j : Fin 24, j ≠ i → j ≠ negI i →
    ((∀ k, Dvec k ≠ Dvec i + Dvec j ∧ Dvec k ≠ Dvec i - Dvec j) ∧ planeI i j = {i, negI i, j, negI j} ∧ (planeI i j).card = 4) ∨
    ((∃ k, (Dvec k = Dvec i + Dvec j ∨ Dvec k = Dvec i - Dvec j) ∧ planeI i j = {i, negI i, j, negI j, k, negI k}) ∧ (planeI i j).card = 6) := by
  decide +kernel

/-- the enumeration in the proof of Lemma 9.2: `16` planes with three pairs and `18` with two -/
theorem lemma_9_2_count : (((Finset.univ : Finset (Fin 24 × Fin 24)).filter fun p => p.2 ≠ p.1 ∧ p.2 ≠ negI p.1).image fun p => planeI p.1 p.2).card = 34 ∧
    ((((Finset.univ : Finset (Fin 24 × Fin 24)).filter fun p => p.2 ≠ p.1 ∧ p.2 ≠ negI p.1).image fun p => planeI p.1 p.2).filter fun s => s.card = 6).card = 16 ∧
    ((((Finset.univ : Finset (Fin 24 × Fin 24)).filter fun p => p.2 ≠ p.1 ∧ p.2 ≠ negI p.1).image fun p => planeI p.1 p.2).filter fun s => s.card = 4).card = 18 := by
  decide +kernel

lemma minors_of_comb {u v w : IV} {n p r : ℤ} (hn : n ≠ 0) (h1 : n * w.1 = p * u.1 + r * v.1) (h2 : n * w.2.1 = p * u.2.1 + r * v.2.1)
    (h3 : n * w.2.2.1 = p * u.2.2.1 + r * v.2.2.1) (h4 : n * w.2.2.2 = p * u.2.2.2 + r * v.2.2.2) : minors u v w = 0 := by
  have z : ∀ x : ℤ, n * x = 0 → x = 0 := fun x h => (mul_eq_zero.1 h).resolve_left hn
  simp only [minors, Prod.mk_eq_zero]
  refine ⟨z _ ?_, z _ ?_, z _ ?_, z _ ?_⟩
  · linear_combination (u.2.1 * v.2.2.1 - u.2.2.1 * v.2.1) * h1 - (u.1 * v.2.2.1 - u.2.2.1 * v.1) * h2 + (u.1 * v.2.1 - u.2.1 * v.1) * h3
  · linear_combination (u.2.1 * v.2.2.2 - u.2.2.2 * v.2.1) * h1 - (u.1 * v.2.2.2 - u.2.2.2 * v.1) * h2 + (u.1 * v.2.1 - u.2.1 * v.1) * h4
  · linear_combination (u.2.2.1 * v.2.2.2 - u.2.2.2 * v.2.2.1) * h1 - (u.1 * v.2.2.2 - u.2.2.2 * v.1) * h3 + (u.1 * v.2.2.1 - u.2.2.1 * v.1) * h4
  · linear_combination (u.2.2.1 * v.2.2.2 - u.2.2.2 * v.2.2.1) * h2 - (u.2.1 * v.2.2.2 - u.2.2.2 * v.2.1) * h3 + (u.2.1 * v.2.2.1 - u.2.2.1 * v.2.1) * h4

lemma toC_comb (n p r : ℤ) (u v w : IV) (h : (n : ℂ) * toC w = p * toC u + r * toC v) :
    n * w.1 = p * u.1 + r * v.1 ∧ n * w.2.1 = p * u.2.1 + r * v.2.1 ∧ n * w.2.2.1 = p * u.2.2.1 + r * v.2.2.1 ∧ n * w.2.2.2 = p * u.2.2.2 + r * v.2.2.2 := by
  have e : toC (n * w.1, n * w.2.1, n * w.2.2.1, n * w.2.2.2) = toC (p * u.1 + r * v.1, p * u.2.1 + r * v.2.1, p * u.2.2.1 + r * v.2.2.1, p * u.2.2.2 + r * v.2.2.2) := by
    unfold toC at h ⊢; push_cast; linear_combination h
  have := toC_injective e
  simp only [Prod.mk.injEq] at this
  exact this

lemma mem_plane {i j k : Fin 24} {a b : ℚ} (h : a • Dc i + b • Dc j = Dc k) : k ∈ planeI i j := by
  have ha : (a.den : ℂ) ≠ 0 := by exact_mod_cast a.den_nz
  have hb : (b.den : ℂ) ≠ 0 := by exact_mod_cast b.den_nz
  have ea : (a : ℂ) = a.num / a.den := by exact_mod_cast (Rat.num_div_den a).symm
  have eb : (b : ℂ) = b.num / b.den := by exact_mod_cast (Rat.num_div_den b).symm
  have h1 : ((a.den * b.den : ℤ) : ℂ) * toC (Dvec k) = ((a.num * b.den : ℤ) : ℂ) * toC (Dvec i) + ((b.num * a.den : ℤ) : ℂ) * toC (Dvec j) := by
    rw [Rat.smul_def, Rat.smul_def, ea, eb] at h
    change _ = toC (Dvec k) at h
    rw [← h]; change _ * (_ * toC (Dvec i) + _ * toC (Dvec j)) = _
    push_cast; field_simp
  obtain ⟨g1, g2, g3, g4⟩ := toC_comb _ _ _ _ _ _ h1
  rw [planeI, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, minors_of_comb (by have := a.den_nz; have := b.den_nz; positivity) g1 g2 g3 g4⟩

/-- **Lemma 9.2.** Let a two-dimensional `ℚ`-subspace `V` (of `ℚ(ζ)`) contain two linearly independent elements `d₁, d₂` of `D`. Then `V ∩ D` consists of two pairs `±d₁, ±d₂`,
and then `±d₁ ± d₂ ∉ D`, or of three pairs `±d₁, ±d₂, ±d₃` which form a triad, `d₃ = d₁ + d₂` or `d₃ = d₁ - d₂`. -/
theorem lemma_9_2 (V : Submodule ℚ ℂ) (hV : Module.finrank ℚ V = 2) {d₁ d₂ : ℂ} (h1 : d₁ ∈ Set.range Dc) (h2 : d₂ ∈ Set.range Dc) (m1 : d₁ ∈ V) (m2 : d₂ ∈ V)
    (hi : LinearIndependent ℚ ![d₁, d₂]) :
    ((V : Set ℂ) ∩ Set.range Dc = {d₁, -d₁, d₂, -d₂} ∧ ((V : Set ℂ) ∩ Set.range Dc).ncard = 4 ∧
      d₁ + d₂ ∉ Set.range Dc ∧ d₁ - d₂ ∉ Set.range Dc ∧ -d₁ + d₂ ∉ Set.range Dc ∧ -d₁ - d₂ ∉ Set.range Dc) ∨
    ∃ d₃ ∈ Set.range Dc, (d₃ = d₁ + d₂ ∨ d₃ = d₁ - d₂) ∧ (V : Set ℂ) ∩ Set.range Dc = {d₁, -d₁, d₂, -d₂, d₃, -d₃} ∧ ((V : Set ℂ) ∩ Set.range Dc).ncard = 6 := by
  obtain ⟨i, rfl⟩ := h1
  obtain ⟨j, rfl⟩ := h2
  have hi' := LinearIndependent.pair_iff.1 hi
  have n1 : j ≠ i := by
    rintro rfl
    have := (hi' 1 (-1) (by simp)).1
    exact one_ne_zero this
  have n2 : j ≠ negI i := by
    rintro rfl
    have := (hi' 1 1 (by rw [Dc_negI]; simp)).1
    exact one_ne_zero this
  have hfin : Module.Finite ℚ V := Module.finite_of_finrank_eq_succ hV
  have hsp : Submodule.span ℚ {Dc i, Dc j} = V := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by rintro x (rfl | rfl); exacts [m1, m2])) ?_
    have := finrank_span_eq_card hi
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at this
    rw [this, hV]; simp
  have hinj : Function.Injective Dc := Dc_injective
  have e : (V : Set ℂ) ∩ Set.range Dc = Dc '' (planeI i j : Set (Fin 24)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨hx, k, rfl⟩
      rw [SetLike.mem_coe, ← hsp, Submodule.mem_span_pair] at hx
      obtain ⟨a, b, h⟩ := hx
      exact ⟨k, mem_plane h, rfl⟩
    · rintro _ ⟨k, hk, rfl⟩
      refine ⟨?_, k, rfl⟩
      rw [Finset.mem_coe] at hk
      rw [SetLike.mem_coe]
      rcases plane_check i j n1 n2 with ⟨-, h, -⟩ | ⟨⟨l, hl, h⟩, -⟩
      · rw [h] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl
        exacts [m1, by rw [Dc_negI]; exact V.neg_mem m1, m2, by rw [Dc_negI]; exact V.neg_mem m2]
      · have ml : Dc l ∈ V := by
          rcases hl with hl | hl
          · have : Dc l = Dc i + Dc j := by rw [Dc, hl, toC_add]; rfl
            rw [this]; exact V.add_mem m1 m2
          · have : Dc l = Dc i - Dc j := by rw [Dc, hl, sub_eq_add_neg, toC_add, toC_neg]; rfl
            rw [this]; exact V.sub_mem m1 m2
        rw [h] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [m1, by rw [Dc_negI]; exact V.neg_mem m1, m2, by rw [Dc_negI]; exact V.neg_mem m2, ml, by rw [Dc_negI]; exact V.neg_mem ml]
  have hc : ((V : Set ℂ) ∩ Set.range Dc).ncard = (planeI i j).card := by
    rw [e, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  rcases plane_check i j n1 n2 with ⟨h, h7, h8⟩ | ⟨⟨l, hl, h7⟩, h8⟩
  · left
    have a1 : Dc i + Dc j ∉ Set.range Dc := by
      rintro ⟨k, hk⟩
      refine (h k).1 (toC_injective ?_); rw [toC_add]; exact hk
    have a2 : Dc i - Dc j ∉ Set.range Dc := by
      rintro ⟨k, hk⟩
      refine (h k).2 (toC_injective ?_); rw [sub_eq_add_neg, toC_add, toC_neg, ← sub_eq_add_neg]; exact hk
    refine ⟨?_, by rw [hc, h8], a1, a2, ?_, ?_⟩
    · rw [e, h7]; simp [Set.image_insert_eq, Dc_negI]
    · rintro ⟨k, hk⟩; exact a2 ⟨negI k, by rw [Dc_negI, hk]; ring⟩
    · rintro ⟨k, hk⟩; exact a1 ⟨negI k, by rw [Dc_negI, hk]; ring⟩
  · right
    refine ⟨Dc l, ⟨l, rfl⟩, ?_, ?_, by rw [hc, h8]⟩
    · rcases hl with hl | hl
      · left; rw [Dc, hl, toC_add]; rfl
      · right; rw [Dc, hl, sub_eq_add_neg, toC_add, toC_neg]; rfl
    · rw [e, h7]; simp [Set.image_insert_eq, Dc_negI]

/-! ### Proposition 9.3 -/

/-- **Proposition 9.3** with `c = 1/100000`: let `Λ` be a lattice generated by two vectors of length at most `ℓ`, and `N` a symmetric set of vectors of the dual lattice at distance less than
`c ℓ⁻⁴` from the two circles. Every real trigonometric polynomial with wave vectors in `N` satisfies `m₃² ≤ (40/141) m₂ m₄`, and consequently `E_r(u) ≥ (r - 10/141) m₂`. -/
theorem proposition_9_3 {p₁ p₂ : ℂ} (hp : crs p₁ p₂ ≠ 0) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (h₁ : ‖p₁‖ ≤ ℓ) (h₂ : ‖p₂‖ ≤ ℓ) {N : Finset ℂ} (hneg : ∀ k ∈ N, -k ∈ N)
    (hN : ∀ k ∈ N, k ∈ dualL p₁ p₂ ∧ nearK (1 / (100000 * ℓ ^ 4)) k) {a : ℂ → ℂ} (ha : ∀ k, a (-k) = (starRingEnd ℂ) (a k)) :
    (M3 N a).re ^ 2 ≤ 40 / 141 * M2 N a * (M4 N a).re ∧ ∀ r, (r - 10 / 141) * M2 N a ≤ energy r N a := by
  have hl4 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ
  have hδ1 : 1 / (100000 * ℓ ^ 4) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hT : TriadSet N := triadSet (ε := 5 * (1 / (100000 * ℓ ^ 4))) (dualL_lat hp hℓ h₁ h₂) (by apply le_of_eq; field_simp; norm_num) (by positivity)
    (fun k hk => ⟨(hN k hk).1, (hN k hk).2.radN (by linarith)⟩) hneg
  have h := m3_sq_le hT ha
  have h0 := M2_nonneg N a
  have h4 : M2 N a ^ 2 ≤ (M4 N a).re := by
    have := m4_ge hT ha
    have h7 : 0 ≤ ∑ p ∈ N, sqc N a p := Finset.sum_nonneg fun p _ => sqc_nonneg p
    linarith
  refine ⟨by linarith, fun r => ?_⟩
  rw [energy]
  have h40 : 0 ≤ (M4 N a).re := (sq_nonneg _).trans h4
  have h7 : (M3 N a).re ≤ 10 / 141 * M2 N a + (M4 N a).re := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [sq_nonneg (10 / 141 * M2 N a - (M4 N a).re)]
  linarith
end Dodecagonal
