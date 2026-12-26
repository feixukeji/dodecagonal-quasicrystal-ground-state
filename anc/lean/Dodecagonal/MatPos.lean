import Dodecagonal.Mult

/-! # Positivity of matrix multipliers -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex
open scoped InnerProductSpace ENNReal

lemma disc2 {a b d : ℝ} (h : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * d * (x * y) + b * y ^ 2) : 0 ≤ a ∧ 0 ≤ b ∧ d ^ 2 ≤ a * b := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hb : 0 ≤ b := by simpa using h 0 1
  refine ⟨ha, hb, ?_⟩
  have h1 := h b (-d)
  have h2 := h (-d) a
  have h3 := h 1 1
  have h4 := h 1 (-1)
  rcases eq_or_lt_of_le ha with ha' | ha'
  · rcases eq_or_lt_of_le hb with hb' | hb'
    · subst ha' hb'; nlinarith
    · by_contra hc; push Not at hc
      nlinarith [mul_pos hb' (sub_pos.2 hc)]
  · by_contra hc; push Not at hc
    nlinarith [mul_pos ha' (sub_pos.2 hc)]

/-- one step of the Cholesky decomposition -/
lemma chol_step {a d b : ℝ} (ha : 0 ≤ a) (h : d ^ 2 ≤ a * b) : √a * (d / √a) = d ∧ (d / √a) ^ 2 ≤ b ∨ a = 0 ∧ d = 0 := by
  rcases eq_or_lt_of_le ha with h0 | h0
  · right; subst h0; exact ⟨rfl, by nlinarith [sq_nonneg d]⟩
  · left
    have h1 := Real.sqrt_pos.2 h0
    refine ⟨by field_simp, ?_⟩
    rw [div_pow, Real.sq_sqrt ha, div_le_iff₀ h0]; linarith

noncomputable def L12 (a d : ℝ) : ℝ := d / √a
noncomputable def L22 (a b d : ℝ) : ℝ := √(b - L12 a d ^ 2)
noncomputable def L23 (a b d e f : ℝ) : ℝ := (f - L12 a d * L12 a e) / √(b - L12 a d ^ 2)
noncomputable def L33 (a b c d e f : ℝ) : ℝ := √(c - L12 a e ^ 2 - L23 a b d e f ^ 2)

theorem chol {a b c d e f : ℝ} (h : ∀ x y z : ℝ, 0 ≤ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * (x * y) + 2 * e * (x * z) + 2 * f * (y * z)) :
    a = √a ^ 2 ∧ d = √a * L12 a d ∧ e = √a * L12 a e ∧ b = L12 a d ^ 2 + L22 a b d ^ 2 ∧ f = L12 a d * L12 a e + L22 a b d * L23 a b d e f
      ∧ c = L12 a e ^ 2 + L23 a b d e f ^ 2 + L33 a b c d e f ^ 2 := by
  obtain ⟨ha, hb, hd⟩ := disc2 (a := a) (b := b) (d := d) fun x y => by have := h x y 0; linarith
  obtain ⟨_, hc, he⟩ := disc2 (a := a) (b := c) (d := e) fun x y => by have := h x 0 y; linarith
  have k1 : √a * L12 a d = d := by
    rcases chol_step ha hd with h1 | h1
    · exact h1.1
    · rw [h1.1, h1.2]; simp
  have k2 : √a * L12 a e = e := by
    rcases chol_step ha he with h1 | h1
    · exact h1.1
    · rw [h1.1, h1.2]; simp
  have h2 : ∀ y z : ℝ, 0 ≤ (b - L12 a d ^ 2) * y ^ 2 + 2 * (f - L12 a d * L12 a e) * (y * z) + (c - L12 a e ^ 2) * z ^ 2 := by
    intro y z
    rcases eq_or_lt_of_le ha with h0 | h0
    · have e1 : L12 a d = 0 := by rw [L12, ← h0]; simp
      have e2 : L12 a e = 0 := by rw [L12, ← h0]; simp
      rw [e1, e2]; have := h 0 y z; linarith
    · have hs := Real.sqrt_pos.2 h0
      have hq := h (-(L12 a d * y + L12 a e * z) / √a) y z
      have h3 := Real.sq_sqrt ha
      rw [← k1, ← k2] at hq
      nth_rewrite 1 [← h3] at hq
      simp only [k1, k2] at hq
      have e3 : √a ^ 2 * (-(L12 a d * y + L12 a e * z) / √a) ^ 2 = (L12 a d * y + L12 a e * z) ^ 2 := by field_simp
      have e4 : 2 * (√a * L12 a d) * (-(L12 a d * y + L12 a e * z) / √a * y) = -2 * L12 a d * (L12 a d * y + L12 a e * z) * y := by field_simp
      have e5 : 2 * (√a * L12 a e) * (-(L12 a d * y + L12 a e * z) / √a * z) = -2 * L12 a e * (L12 a d * y + L12 a e * z) * z := by field_simp
      have hq := h (-(L12 a d * y + L12 a e * z) / √a) y z
      have e6 : a * (-(L12 a d * y + L12 a e * z) / √a) ^ 2 = (L12 a d * y + L12 a e * z) ^ 2 := by rw [← e3, h3]
      rw [k1] at e4
      rw [k2] at e5
      rw [e6, e4, e5] at hq
      nlinarith [hq]
  obtain ⟨hb2, hc2, hf2⟩ := disc2 h2
  have k3 : L22 a b d * L23 a b d e f = f - L12 a d * L12 a e := by
    rcases chol_step hb2 hf2 with h1 | h1
    · exact h1.1
    · rw [L22, h1.1, h1.2]; simp
  have k4 : L23 a b d e f ^ 2 ≤ c - L12 a e ^ 2 := by
    rcases chol_step hb2 hf2 with h1 | h1
    · exact h1.2
    · rw [L23, h1.1, h1.2]; simpa using hc2
  refine ⟨(Real.sq_sqrt ha).symm, k1.symm, k2.symm, ?_, by rw [k3]; ring, ?_⟩
  · rw [L22, Real.sq_sqrt hb2]; ring
  · rw [L33, Real.sq_sqrt (by linarith)]; ring

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)

/-- real bounded measurable multipliers -/
def Bmr (a : ℂ → ℝ) : Prop := Measurable a ∧ ∃ B : ℝ, ∀ k, |a k| ≤ B
variable {a b c d e f : ℂ → ℝ}
lemma Bmr.bmu (h : Bmr a) : Bmu fun k => (a k : ℂ) := by
  obtain ⟨h1, B, hB⟩ := h
  exact ⟨Complex.measurable_ofReal.comp h1, B, fun k => by rw [Complex.norm_real]; exact hB k⟩
lemma Bmr.mul (h : Bmr a) (h' : Bmr b) : Bmr fun k => a k * b k := by
  obtain ⟨h1, B, hB⟩ := h
  obtain ⟨h1', B', hB'⟩ := h'
  exact ⟨h1.mul h1', B * B', fun k => by rw [abs_mul]; exact mul_le_mul (hB k) (hB' k) (abs_nonneg _) ((abs_nonneg _).trans (hB k))⟩
lemma Bmr.of_sq (h : Bmr a) (hm : Measurable b) (hb : ∀ k, b k ^ 2 ≤ a k) : Bmr b := by
  obtain ⟨h1, B, hB⟩ := h
  exact ⟨hm, √B, fun k => Real.abs_le_sqrt ((hb k).trans ((le_abs_self _).trans (hB k)))⟩

/-- a real multiplier -/
noncomputable def rs (f : X) (a : ℂ → ℝ) : X := R.sp f fun k => (a k : ℂ)

lemma rs_inner (ha : Bmr a) (hb : Bmr b) (f g : X) : ⟪R.rs f a, R.rs g b⟫_ℂ = ⟪f, R.rs g fun k => a k * b k⟫_ℂ := by
  rw [rs, rs, R.inner_sp_sp ha.bmu hb.bmu, rs]
  congr 2; funext k; rw [conj_ofReal, ofReal_mul]
lemma rs_add (ha : Bmr a) (hb : Bmr b) (f : X) : R.rs f (fun k => a k + b k) = R.rs f a + R.rs f b := by
  rw [rs, rs, rs, ← R.sp_add (ha.bmu.memLp _) (hb.bmu.memLp _)]
  congr 1; funext k; rw [ofReal_add]
lemma rs_vadd (ha : Bmr a) (f g : X) : R.rs (f + g) a = R.rs f a + R.rs g a := R.sp_vadd ha.bmu f g
lemma rs_vsmul (ha : Bmr a) (c : ℂ) (f : X) : R.rs (c • f) a = c • R.rs f a := R.sp_vsmul ha.bmu c f

theorem matpos (ha : Bmr a) (hb : Bmr b) (hc : Bmr c) (hd : Measurable d) (he : Measurable e) (hf : Measurable f)
    (h : ∀ k, ∀ x y z : ℝ, 0 ≤ a k * x ^ 2 + b k * y ^ 2 + c k * z ^ 2 + 2 * d k * (x * y) + 2 * e k * (x * z) + 2 * f k * (y * z)) (x y z : X) :
    0 ≤ (⟪x, R.rs x a⟫_ℂ + ⟪y, R.rs y b⟫_ℂ + ⟪z, R.rs z c⟫_ℂ + 2 * ⟪x, R.rs y d⟫_ℂ + 2 * ⟪x, R.rs z e⟫_ℂ + 2 * ⟪y, R.rs z f⟫_ℂ).re := by
  have ch := fun k => chol (h k)
  have m1 : Measurable fun k => √(a k) := ha.1.sqrt
  have m2 : Measurable fun k => L12 (a k) (d k) := hd.div m1
  have m3 : Measurable fun k => L12 (a k) (e k) := he.div m1
  have m4 : Measurable fun k => L22 (a k) (b k) (d k) := (hb.1.sub (m2.pow_const 2)).sqrt
  have m5 : Measurable fun k => L23 (a k) (b k) (d k) (e k) (f k) := (hf.sub (m2.mul m3)).div m4
  have m6 : Measurable fun k => L33 (a k) (b k) (c k) (d k) (e k) (f k) := ((hc.1.sub (m3.pow_const 2)).sub (m5.pow_const 2)).sqrt
  have b1 : Bmr fun k => √(a k) := ha.of_sq m1 fun k => (ch k).1.ge
  have b2 : Bmr fun k => L12 (a k) (d k) := hb.of_sq m2 fun k => by nlinarith [(ch k).2.2.2.1, sq_nonneg (L22 (a k) (b k) (d k))]
  have b3 : Bmr fun k => L12 (a k) (e k) := hc.of_sq m3 fun k => by nlinarith [(ch k).2.2.2.2.2, sq_nonneg (L23 (a k) (b k) (d k) (e k) (f k)), sq_nonneg (L33 (a k) (b k) (c k) (d k) (e k) (f k))]
  have b4 : Bmr fun k => L22 (a k) (b k) (d k) := hb.of_sq m4 fun k => by nlinarith [(ch k).2.2.2.1, sq_nonneg (L12 (a k) (d k))]
  have b5 : Bmr fun k => L23 (a k) (b k) (d k) (e k) (f k) := hc.of_sq m5 fun k => by nlinarith [(ch k).2.2.2.2.2, sq_nonneg (L12 (a k) (e k)), sq_nonneg (L33 (a k) (b k) (c k) (d k) (e k) (f k))]
  have b6 : Bmr fun k => L33 (a k) (b k) (c k) (d k) (e k) (f k) := hc.of_sq m6 fun k => by nlinarith [(ch k).2.2.2.2.2, sq_nonneg (L12 (a k) (e k)), sq_nonneg (L23 (a k) (b k) (d k) (e k) (f k))]
  generalize hl1 : (fun k => √(a k)) = l1 at *
  generalize hl2 : (fun k => L12 (a k) (d k)) = l2 at *
  generalize hl3 : (fun k => L12 (a k) (e k)) = l3 at *
  generalize hl4 : (fun k => L22 (a k) (b k) (d k)) = l4 at *
  generalize hl5 : (fun k => L23 (a k) (b k) (d k) (e k) (f k)) = l5 at *
  generalize hl6 : (fun k => L33 (a k) (b k) (c k) (d k) (e k) (f k)) = l6 at *
  have ea : a = fun k => l1 k * l1 k := by subst hl1; funext k; rw [← sq]; exact (ch k).1
  have ed : d = fun k => l1 k * l2 k := by subst hl1 hl2; funext k; exact (ch k).2.1
  have ee : e = fun k => l1 k * l3 k := by subst hl1 hl3; funext k; exact (ch k).2.2.1
  have eb : b = fun k => l2 k * l2 k + l4 k * l4 k := by subst hl2 hl4; funext k; rw [← sq, ← sq]; exact (ch k).2.2.2.1
  have ef : f = fun k => l2 k * l3 k + l4 k * l5 k := by subst hl2 hl3 hl4 hl5; funext k; exact (ch k).2.2.2.2.1
  have ec : c = fun k => l3 k * l3 k + (l5 k * l5 k + l6 k * l6 k) := by subst hl3 hl5 hl6; funext k; rw [← sq, ← sq, ← sq, ← add_assoc]; exact (ch k).2.2.2.2.2
  have p1 := @inner_self_nonneg ℂ X _ _ _ (R.rs x l1 + R.rs y l2 + R.rs z l3)
  have p2 := @inner_self_nonneg ℂ X _ _ _ (R.rs y l4 + R.rs z l5)
  have p3 := @inner_self_nonneg ℂ X _ _ _ (R.rs z l6)
  have b55 := b5.mul b5
  have b66 := b6.mul b6
  have b56 : Bmr fun k => l5 k * l5 k + l6 k * l6 k := by
    obtain ⟨q1, B, hB⟩ := b55
    obtain ⟨q2, B', hB'⟩ := b66
    exact ⟨q1.add q2, B + B', fun k => (abs_add_le _ _).trans (add_le_add (hB k) (hB' k))⟩
  rw [ea, eb, ec, ed, ee, ef, R.rs_add (b2.mul b2) (b4.mul b4), R.rs_add (b3.mul b3) b56, R.rs_add b55 b66, R.rs_add (b2.mul b3) (b4.mul b5)]
  simp only [inner_add_left, inner_add_right, RCLike.re_to_complex, add_re] at p1 p2 p3
  have sy : ∀ u v : X, (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := fun u v => inner_re_symm (𝕜 := ℂ) u v
  rw [sy (R.rs y l2) (R.rs x l1), sy (R.rs z l3) (R.rs x l1), sy (R.rs z l3) (R.rs y l2)] at p1
  rw [sy (R.rs z l5) (R.rs y l4)] at p2
  simp only [R.rs_inner, b1, b2, b3, b4, b5, b6] at p1 p2 p3
  simp only [inner_add_right, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  linarith

end Rep
end Dodecagonal
