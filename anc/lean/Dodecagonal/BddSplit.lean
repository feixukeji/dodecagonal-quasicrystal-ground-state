import Dodecagonal.BoundedThm
import Dodecagonal.Theorem81

/-! # Cut-offs near the two circles, and the splitting `φ = u + h`, `u = χ(D) φ` -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped SchwartzMap InnerProductSpace ENNReal
open P81

/-- **the cut-off `χ` of Theorem 9.4**: smooth, radial, with values in `[0,1]`, supported in `A₁ ∪ A_q` and equal to `1` near the circles -/
structure ShellCut (η : ℝ) (χ : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ sminf χ
  radial : ∀ k k', ‖k‖ = ‖k'‖ → χ k = χ k'
  nonneg : ∀ k, 0 ≤ χ k
  le_one : ∀ k, χ k ≤ 1
  supp : ∀ k, χ k ≠ 0 → k ∈ Ash 1 η ∪ Ash q η
  near : ∃ a, 0 < a ∧ ∀ k ∈ Ash 1 a ∪ Ash q a, χ k = 1

namespace ShellCut
variable {η : ℝ} {χ : ℂ → ℝ}

/-- the two parts of the cut-off -/
noncomputable def p1 (χ : ℂ → ℝ) (k : ℂ) : ℝ := χ k * z1 k
noncomputable def pq (χ : ℂ → ℝ) (k : ℂ) : ℝ := χ k * zr k

noncomputable def c1 (c : ShellCut η χ) : Cut0 where
  f k := (p1 χ k : ℂ)
  smooth := by
    have : (fun k => (p1 χ k : ℂ)) = fun k => (χ k : ℂ) * zet1.f k := funext fun k => by rw [p1, zet1_f]; push_cast; rfl
    rw [this]; exact (Complex.ofRealCLM.contDiff.comp c.smooth).mul zet1.smooth
  supp := by
    have : (fun k => (p1 χ k : ℂ)) = fun k => (χ k : ℂ) * zet1.f k := funext fun k => by rw [p1, zet1_f]; push_cast; rfl
    rw [this]; exact zet1.supp.mul_left
noncomputable def cq (c : ShellCut η χ) : Cut0 where
  f k := (pq χ k : ℂ)
  smooth := by
    have : (fun k => (pq χ k : ℂ)) = fun k => (χ k : ℂ) * zetr.f k := funext fun k => by rw [pq, zetr_f]; push_cast; rfl
    rw [this]; exact (Complex.ofRealCLM.contDiff.comp c.smooth).mul zetr.smooth
  supp := by
    have : (fun k => (pq χ k : ℂ)) = fun k => (χ k : ℂ) * zetr.f k := funext fun k => by rw [pq, zetr_f]; push_cast; rfl
    rw [this]; exact zetr.supp.mul_left

variable (c : ShellCut η χ) (hη : η ≤ 1 / 1000000)
include c
lemma meas : Measurable χ := c.smooth.continuous.measurable
lemma bmr : Bmr χ := ⟨c.meas, 1, fun k => by rw [abs_of_nonneg (c.nonneg k)]; exact c.le_one k⟩
lemma bmr' : Bmr fun k => 1 - χ k := ⟨measurable_const.sub c.meas, 1, fun k => by rw [abs_of_nonneg (by linarith [c.le_one k])]; linarith [c.nonneg k]⟩
lemma bmr1 : Bmr (p1 χ) := c.bmr.mul z1_bmr
lemma bmrq : Bmr (pq χ) := c.bmr.mul zr_bmr
lemma abs1 (k : ℂ) : |χ k| ≤ 1 := by rw [abs_of_nonneg (c.nonneg k)]; exact c.le_one k
lemma abs1' (k : ℂ) : |1 - χ k| ≤ 1 := by rw [abs_of_nonneg (by linarith [c.le_one k])]; linarith [c.nonneg k]

include hη in
lemma cases (k : ℂ) (hk : χ k ≠ 0) : (k ∈ Ash 1 η ∧ z1 k = 1 ∧ zr k = 0) ∨ (k ∈ Ash q η ∧ z1 k = 0 ∧ zr k = 1) := by
  obtain ⟨q1, q2, q3, q4⟩ := q_num
  have h5 : η ≤ 1 / 100000 := by linarith
  have r := rr_bds
  rcases c.supp k hk with h | h
  · have h1 := (Ash_sq h h5 (by norm_num) (by norm_num)).1
    rw [one_pow] at h1
    have h2 := abs_le.1 h1
    exact Or.inl ⟨h, rbp_one (by linarith), rbp_zero (le_trans (by linarith) (neg_le_abs _))⟩
  · have h1 := (Ash_sq h h5 (by linarith) (by linarith)).1
    rw [q2r] at h1
    have h2 := abs_le.1 h1
    exact Or.inr ⟨h, rbp_zero (le_trans (by linarith) (le_abs_self _)), rbp_one (by linarith)⟩
include hη in
lemma sum (k : ℂ) : p1 χ k + pq χ k = χ k := by
  rw [p1, pq]
  by_cases hk : χ k = 0
  · rw [hk]; ring
  · rcases c.cases hη k hk with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2] <;> ring
include hη in
lemma mem1 {k : ℂ} (hk : p1 χ k ≠ 0) : k ∈ Ash 1 η := by
  rcases c.cases hη k (left_ne_zero_of_mul hk) with ⟨h, -, -⟩ | ⟨-, h1, -⟩
  · exact h
  · exact absurd h1 (right_ne_zero_of_mul hk)
include hη in
lemma memq {k : ℂ} (hk : pq χ k ≠ 0) : k ∈ Ash q η := by
  rcases c.cases hη k (left_ne_zero_of_mul hk) with ⟨-, -, h1⟩ | ⟨h, -, -⟩
  · exact absurd h1 (right_ne_zero_of_mul hk)
  · exact h
include hη in
/-- the defects are controlled by the elastic energy -/
lemma W_sum (k : ℂ) : p1 χ k ^ 2 * (‖k‖ ^ 2 - 1) ^ 2 + pq χ k ^ 2 * (‖k‖ ^ 2 - rr) ^ 2 ≤ χ k ^ 2 * Wsym k := by
  have h0 := mul_nonneg (sq_nonneg (χ k)) (Wsym_nonneg k)
  have r := rr_bds
  rw [p1, pq]
  by_cases hk : χ k = 0
  · rw [hk]; simp
  · rcases c.cases hη k hk with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
    · have h3 := abs_lt.1 (z1_z k (by rw [h1]; exact one_ne_zero))
      have h4 : (‖k‖ ^ 2 - 1) ^ 2 ≤ Wsym k := by
        rw [Wsym, Q_rr]
        have : 1 ≤ (rr - ‖k‖ ^ 2) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (1 - ‖k‖ ^ 2)]
      have := mul_le_mul_of_nonneg_left h4 (sq_nonneg (χ k)); linarith
    · have h3 := abs_lt.1 (zr_z k (by rw [h2]; exact one_ne_zero))
      have h4 : (‖k‖ ^ 2 - rr) ^ 2 ≤ Wsym k := by
        rw [Wsym, Q_rr]
        have : 1 ≤ (1 - ‖k‖ ^ 2) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (rr - ‖k‖ ^ 2)]
      have := mul_le_mul_of_nonneg_left h4 (sq_nonneg (χ k)); linarith
/-- the weight is bounded below on the spectrum of `h` -/
lemma W_h : ∃ w : ℝ, 0 < w ∧ ∀ k, (1 - χ k) ^ 2 ≤ w * ((1 - χ k) ^ 2 * Wsym k) := by
  obtain ⟨a, ha, h⟩ := c.near
  refine ⟨1 / a ^ 2, by positivity, fun k => ?_⟩
  by_cases hk : k ∈ Ash 1 a ∪ Ash q a
  · rw [h k hk]; norm_num
  have h1 : a < |‖k‖ - 1| := not_le.1 fun h' => hk (Or.inl h')
  have h2 : a < |‖k‖ - q| := not_le.1 fun h' => hk (Or.inr h')
  obtain ⟨q1, q2, q3, q4⟩ := q_num
  have r := rr_bds
  have n0 := norm_nonneg k
  have h3 : a ^ 2 ≤ (1 - ‖k‖ ^ 2) ^ 2 := by
    have e : (1 - ‖k‖ ^ 2) ^ 2 = |‖k‖ - 1| ^ 2 * (‖k‖ + 1) ^ 2 := by rw [sq_abs]; ring
    rw [e]
    have a1 := pow_le_pow_left₀ ha.le h1.le 2
    have a2 : 1 ≤ (‖k‖ + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg |‖k‖ - 1|]
  have h4 : a ^ 2 ≤ (rr - ‖k‖ ^ 2) ^ 2 := by
    have e : (rr - ‖k‖ ^ 2) ^ 2 = |‖k‖ - q| ^ 2 * (‖k‖ + q) ^ 2 := by rw [sq_abs, ← q2r]; ring
    rw [e]
    have a1 := pow_le_pow_left₀ ha.le h2.le 2
    have a2 : 1 ≤ (‖k‖ + q) ^ 2 := by nlinarith
    nlinarith [sq_nonneg |‖k‖ - q|]
  have h5 : a ^ 2 ≤ Wsym k := by
    rw [Wsym, Q_rr]
    rcases le_total (‖k‖ ^ 2) (rr - 1) with h | h
    · have : 1 ≤ (rr - ‖k‖ ^ 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 - ‖k‖ ^ 2)]
    · have : 1 ≤ (1 - ‖k‖ ^ 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (rr - ‖k‖ ^ 2)]
  have h6 : 1 ≤ 1 / a ^ 2 * Wsym k := by rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact h5
  nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg (1 - χ k))]
lemma W_split (k : ℂ) : χ k ^ 2 * Wsym k + (1 - χ k) ^ 2 * Wsym k ≤ Wsym k := by
  have h1 := c.nonneg k
  have h2 := c.le_one k
  have h3 := Wsym_nonneg k
  have h4 : χ k ^ 2 + (1 - χ k) ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h4 h3]
lemma kr_real1 (y : ℂ) : (starRingEnd ℂ) (c.c1.kr y) = c.c1.kr y :=
  Cut0.kr_real _ (fun k => conj_ofReal _) (fun k => by change ((p1 χ (-k) : ℝ) : ℂ) = (p1 χ k : ℂ); rw [p1, p1, c.radial (-k) k (norm_neg k), z1, rbp, rbp, norm_neg]) y
lemma kr_realq (y : ℂ) : (starRingEnd ℂ) (c.cq.kr y) = c.cq.kr y :=
  Cut0.kr_real _ (fun k => conj_ofReal _) (fun k => by change ((pq χ (-k) : ℝ) : ℂ) = (pq χ k : ℂ); rw [pq, pq, c.radial (-k) k (norm_neg k), zr, rbp, rbp, norm_neg]) y
end ShellCut

/-- such cut-offs exist for every `η > 0` -/
lemma exists_shellCut {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 1000000) : ∃ χ, ShellCut η χ := by
  obtain ⟨q1, q2, q3, q4⟩ := q_num
  have r := rr_bds
  have k1 : ∀ {ρ : ℝ} {k : ℂ}, 1 ≤ ρ → |‖k‖ ^ 2 - ρ ^ 2| ≤ η → |‖k‖ - ρ| ≤ η := fun {ρ k} h h' => by
    have e : ‖k‖ ^ 2 - ρ ^ 2 = (‖k‖ - ρ) * (‖k‖ + ρ) := by ring
    rw [e, abs_mul] at h'
    have : 1 ≤ |‖k‖ + ρ| := by rw [abs_of_nonneg (by positivity)]; linarith [norm_nonneg k]
    nlinarith [abs_nonneg (‖k‖ - ρ)]
  let f1 : ℂ → ℝ := rbp 1 (η / 2) η (by positivity) (by linarith)
  let fq : ℂ → ℝ := rbp rr (η / 2) η (by positivity) (by linarith)
  have hs1 : ∀ k, f1 k ≠ 0 → |‖k‖ ^ 2 - 1| < η := fun k hk => by by_contra h; exact hk (rbp_zero (not_lt.1 h))
  have hsq : ∀ k, fq k ≠ 0 → |‖k‖ ^ 2 - rr| < η := fun k hk => by by_contra h; exact hk (rbp_zero (not_lt.1 h))
  have hd : ∀ k, f1 k = 0 ∨ fq k = 0 := fun k => by
    by_contra h
    push Not at h
    have a1 := abs_lt.1 (hs1 k h.1)
    have a2 := abs_lt.1 (hsq k h.2)
    linarith
  have cd : ∀ (c a b : ℝ) (ha : 0 < a) (hab : a < b), ContDiff ℝ sminf (rbp c a b ha hab) := fun c a b ha hab => (⟨a, b, ha, hab⟩ : ContDiffBump c).contDiff.comp (contDiff_norm_sq ℝ)
  refine ⟨fun k => f1 k + fq k, (cd _ _ _ _ _).add (cd _ _ _ _ _), fun k k' h => by simp only [f1, fq, rbp, h], fun k => add_nonneg (rbp_nonneg k) (rbp_nonneg k), fun k => ?_, fun k hk => ?_, η / 10, by positivity, fun k hk => ?_⟩
  · rcases hd k with h | h <;> simp only [h, zero_add, add_zero]
    · exact rbp_le k
    · exact rbp_le k
  · rcases hd k with h | h <;> simp only [h, zero_add, add_zero] at hk
    · right; have := hsq k hk; rw [← q2r] at this; exact k1 (by linarith) this.le
    · left; have := hs1 k hk; exact k1 le_rfl (by rw [one_pow]; exact this.le)
  · rcases hk with hk | hk
    · have h1 := (Ash_sq hk (by linarith) (by norm_num) (by norm_num)).1
      rw [one_pow] at h1
      have h2 : f1 k = 1 := rbp_one (by linarith)
      rcases hd k with h | h
      · rw [h2] at h; exact absurd h one_ne_zero
      · simp only [h, h2, add_zero]
    · have h1 := (Ash_sq hk (by linarith) (by linarith) (by linarith)).1
      rw [q2r] at h1
      have h2 : fq k = 1 := rbp_one (by linarith)
      rcases hd k with h | h
      · simp only [h, h2, zero_add]
      · rw [h2] at h; exact absurd h one_ne_zero

section
variable {Ω : Type u} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {φ v h : Ω → ℝ} {M B H : ℝ}

/-- the energy of `v + h`, if `𝔼 v h ≥ 0` -/
lemma split_energy (mu : Measurable v) (mh : Measurable h) (bu : ∀ ω, |v ω| ≤ B) (bh : ∀ ω, |h ω| ≤ H) (a3 : 0 ≤ ∫ ω, v ω * h ω ∂P) {r : ℝ} (hr : 0 ≤ r) :
    (r * ∫ ω, v ω ^ 2 ∂P - ∫ ω, v ω ^ 3 ∂P + ∫ ω, v ω ^ 4 ∂P) + ∫ ω, (4 * v ω ^ 3 - 3 * v ω ^ 2) * h ω ∂P - 3 / 8 * ∫ ω, h ω ^ 2 ∂P
      ≤ r * ∫ ω, (v ω + h ω) ^ 2 ∂P - ∫ ω, (v ω + h ω) ^ 3 ∂P + ∫ ω, (v ω + h ω) ^ 4 ∂P := by
  have i2 := pint (P := P) mu bu 2
  have i3 := pint (P := P) mu bu 3
  have i4 := pint (P := P) mu bu 4
  have j2 := pint (P := P) mh bh 2
  have ig : Integrable (fun ω => (4 * v ω ^ 3 - 3 * v ω ^ 2) * h ω) P := ((i3.const_mul 4).sub (i2.const_mul 3)).mul_bdd (c := H) mh.aestronglyMeasurable (Eventually.of_forall bh)
  have iuh : Integrable (fun ω => v ω * h ω) P := (bint mu bu).mul_bdd (c := H) mh.aestronglyMeasurable (Eventually.of_forall bh)
  have bs : ∀ ω, |v ω + h ω| ≤ B + H := fun ω => (abs_add_le _ _).trans (add_le_add (bu ω) (bh ω))
  have p2 := pint (P := P) (mu.add mh) bs 2
  have p3 := pint (P := P) (mu.add mh) bs 3
  have p4 := pint (P := P) (mu.add mh) bs 4
  have a1 : (∫ ω, v ω ^ 4 ∂P - ∫ ω, v ω ^ 3 ∂P + ∫ ω, (4 * v ω ^ 3 - 3 * v ω ^ 2) * h ω ∂P - 3 / 8 * ∫ ω, h ω ^ 2 ∂P) ≤ ∫ ω, (v ω + h ω) ^ 4 ∂P - ∫ ω, (v ω + h ω) ^ 3 ∂P := by
    have k1 : Integrable (fun ω => v ω ^ 4 - v ω ^ 3) P := i4.sub i3
    have k2 : Integrable (fun ω => v ω ^ 4 - v ω ^ 3 + (4 * v ω ^ 3 - 3 * v ω ^ 2) * h ω) P := k1.add ig
    rw [← integral_const_mul, ← integral_sub i4 i3, ← integral_add k1 ig, ← integral_sub k2 (j2.const_mul _)]
    exact (integral_mono (k2.sub (j2.const_mul _)) (p4.sub p3) fun ω => bdd_pot_split (v ω) (h ω)).trans_eq (integral_sub p4 p3)
  have a2 : ∫ ω, (v ω + h ω) ^ 2 ∂P = ∫ ω, v ω ^ 2 ∂P + 2 * ∫ ω, v ω * h ω ∂P + ∫ ω, h ω ^ 2 ∂P := by
    have k1 : Integrable (fun ω => v ω ^ 2 + 2 * (v ω * h ω)) P := i2.add (iuh.const_mul 2)
    rw [← integral_const_mul, ← integral_add i2 (iuh.const_mul 2), ← integral_add k1 j2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only; ring
  have a4 : 0 ≤ ∫ ω, h ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  rw [a2]
  have := mul_nonneg hr a3
  have := mul_nonneg hr a4
  linarith

lemma split_cross (mu : Measurable v) (mh : Measurable h) (b0 : 0 ≤ B) (bu : ∀ ω, |v ω| ≤ B) (bh : ∀ ω, |h ω| ≤ H) :
    -((4 * B ^ 2 + 3 * B) * √(∫ ω, v ω ^ 2 ∂P) * √(∫ ω, h ω ^ 2 ∂P)) ≤ ∫ ω, (4 * v ω ^ 3 - 3 * v ω ^ 2) * h ω ∂P := by
  have hG : ∀ ω, |4 * v ω ^ 3 - 3 * v ω ^ 2| ≤ (4 * B ^ 2 + 3 * B) * |v ω| := fun ω => by
    rw [show 4 * v ω ^ 3 - 3 * v ω ^ 2 = (4 * v ω ^ 2 - 3 * v ω) * v ω by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (show (0 : ℝ) < 4 by norm_num), abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have := pow_le_pow_left₀ (abs_nonneg _) (bu ω) 2
    have := bu ω
    linarith
  have hG2 : ∀ ω, (4 * v ω ^ 3 - 3 * v ω ^ 2) ^ 2 ≤ (4 * B ^ 2 + 3 * B) ^ 2 * v ω ^ 2 := fun ω => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hG ω) 2; rwa [mul_pow, sq_abs, sq_abs] at this
  have k0 : 0 ≤ 4 * B ^ 2 + 3 * B := by positivity
  have mG : Measurable fun ω => 4 * v ω ^ 3 - 3 * v ω ^ 2 := ((mu.pow_const 3).const_mul 4).sub ((mu.pow_const 2).const_mul 3)
  have hGb : ∀ ω, |4 * v ω ^ 3 - 3 * v ω ^ 2| ≤ (4 * B ^ 2 + 3 * B) * B := fun ω => (hG ω).trans (mul_le_mul_of_nonneg_left (bu ω) k0)
  have c := cs_real (μ := P) (MemLp.of_bound mG.aestronglyMeasurable _ (Eventually.of_forall hGb)) (MemLp.of_bound mh.aestronglyMeasurable _ (Eventually.of_forall bh))
  have d : ∫ ω, (4 * v ω ^ 3 - 3 * v ω ^ 2) ^ 2 ∂P ≤ (4 * B ^ 2 + 3 * B) ^ 2 * ∫ ω, v ω ^ 2 ∂P := by
    rw [← integral_const_mul]
    exact integral_mono (pint mG hGb 2) ((pint mu bu 2).const_mul _) hG2
  have hU : 0 ≤ ∫ ω, v ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hH : 0 ≤ ∫ ω, h ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).1
  rw [mul_pow, mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hH]
  exact c.trans (mul_le_mul_of_nonneg_right d hH)

lemma norm_pow_int {n : ℕ} (hn : n ≠ 0) (he : Even n) (hf : MemLp v n P) : (eLpNorm v n P).toReal ^ n = ∫ ω, v ω ^ n ∂P := by
  have h0 : 0 ≤ ∫ ω, v ω ^ n ∂P := integral_nonneg fun ω => he.pow_nonneg _
  have e : ∫ ω, ‖v ω‖ ^ ((n : ℝ≥0∞).toReal) ∂P = ∫ ω, v ω ^ n ∂P := integral_congr_ae (Eventually.of_forall fun ω => by
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, he.pow_abs])
  rw [hf.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hn) (ENNReal.natCast_ne_top n), e, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), Real.rpow_inv_natCast_pow h0 hn]

/-- `‖v‖₆³ + ‖v‖₄² ≤ (B² + B) ‖v‖₂` for `|v| ≤ B` -/
lemma norms_le (mu : Measurable v) (b0 : 0 ≤ B) (bu : ∀ ω, |v ω| ≤ B) : (eLpNorm v 6 P).toReal ^ 3 + (eLpNorm v 4 P).toReal ^ 2 ≤ (B ^ 2 + B) * √(∫ ω, v ω ^ 2 ∂P) := by
  have hU : 0 ≤ ∫ ω, v ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hb : ∀ p, MemLp v p P := fun p => MemLp.of_bound mu.aestronglyMeasurable B (Eventually.of_forall bu)
  have e6 := norm_pow_int (P := P) (v := v) (n := 6) (by norm_num) (by decide) (hb _)
  have e4 := norm_pow_int (P := P) (v := v) (n := 4) (by norm_num) (by decide) (hb _)
  have b2 : ∀ ω, v ω ^ 2 ≤ B ^ 2 := fun ω => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (bu ω) 2
  have i2 := pint (P := P) mu bu 2
  have i6 : ∫ ω, v ω ^ 6 ∂P ≤ (B ^ 2) ^ 2 * ∫ ω, v ω ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_mono (pint mu bu 6) (i2.const_mul _) fun ω => ?_
    have h1 := pow_le_pow_left₀ (sq_nonneg _) (b2 ω) 2
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (v ω))
    simp only; linarith [show v ω ^ 6 = (v ω ^ 2) ^ 2 * v ω ^ 2 by ring]
  have i4 : ∫ ω, v ω ^ 4 ∂P ≤ B ^ 2 * ∫ ω, v ω ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_mono (pint mu bu 4) (i2.const_mul _) fun ω => ?_
    have h2 := mul_le_mul_of_nonneg_right (b2 ω) (sq_nonneg (v ω))
    simp only; linarith [show v ω ^ 4 = v ω ^ 2 * v ω ^ 2 by ring]
  have h6 : (eLpNorm v 6 P).toReal ^ 3 ≤ B ^ 2 * √(∫ ω, v ω ^ 2 ∂P) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hU, ← pow_mul]
    exact (by exact_mod_cast e6 : (eLpNorm v 6 P).toReal ^ (3 * 2) = _).trans_le i6
  have h4 : (eLpNorm v 4 P).toReal ^ 2 ≤ B * √(∫ ω, v ω ^ 2 ∂P) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hU, ← pow_mul]
    exact (by exact_mod_cast e4 : (eLpNorm v 4 P).toReal ^ (2 * 2) = _).trans_le i4
  linarith
end
end Dodecagonal
