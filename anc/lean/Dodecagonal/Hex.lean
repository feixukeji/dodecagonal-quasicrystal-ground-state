import Dodecagonal.Basic

/-! # One circle: the hexagon lemma and the minimization over the mean square -/

namespace Dodecagonal
open Complex Finset

/-! ### Three amplitudes (Lemma 7.1) -/
section three
variable {x y z p : ℝ}

lemma newton (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * p ^ 2) :
    3 * p * (x * y * z) ≤ x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + x ^ 2 * z ^ 2 := by
  have h1 : 0 ≤ x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + x ^ 2 * z ^ 2 := by positivity
  refine abs_le_of_sq_le_sq' ?_ h1 |>.2
  have h2 : (3 * p * (x * y * z)) ^ 2 = 3 * (x ^ 2 + y ^ 2 + z ^ 2) * (x ^ 2 * y ^ 2 * z ^ 2) := by rw [h]; ring
  rw [h2]
  nlinarith [sq_nonneg (x ^ 2 * y ^ 2 - y ^ 2 * z ^ 2), sq_nonneg (y ^ 2 * z ^ 2 - x ^ 2 * z ^ 2),
    sq_nonneg (x ^ 2 * y ^ 2 - x ^ 2 * z ^ 2)]

lemma sigma2_le (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * p ^ 2) :
    x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + x ^ 2 * z ^ 2 ≤ 3 * p ^ 4 := by
  have h2 : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = 9 * p ^ 4 := by rw [h]; ring
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (x ^ 2 - z ^ 2)]

lemma amgm (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * p ^ 2) :
    x * y * z ≤ p ^ 3 := by
  have h1 := newton hp.le hx hy hz h
  have h2 := sigma2_le h
  have h3 : 3 * p * (x * y * z) ≤ 3 * p * p ^ 3 := by nlinarith
  exact le_of_mul_le_mul_left h3 (by positivity)

lemma amgm_eq (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * p ^ 2)
    (he : x * y * z = p ^ 3) : x = p ∧ y = p ∧ z = p := by
  have h1 := newton hp.le hx hy hz h
  rw [he] at h1
  have h2 : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = 9 * p ^ 4 := by rw [h]; ring
  have h3 : (x ^ 2 - y ^ 2) ^ 2 + (y ^ 2 - z ^ 2) ^ 2 + (x ^ 2 - z ^ 2) ^ 2 ≤ 0 := by nlinarith
  have a1 : x ^ 2 - y ^ 2 = 0 := by
    have : (x ^ 2 - y ^ 2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (x ^ 2 - z ^ 2)]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have a2 : y ^ 2 - z ^ 2 = 0 := by
    have : (y ^ 2 - z ^ 2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x ^ 2 - z ^ 2)]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have b1 : x ^ 2 = p ^ 2 := by linarith
  have b2 : y ^ 2 = p ^ 2 := by linarith
  have b3 : z ^ 2 = p ^ 2 := by linarith
  exact ⟨(sq_eq_sq₀ hx hp.le).1 b1, (sq_eq_sq₀ hy hp.le).1 b2, (sq_eq_sq₀ hz hp.le).1 b3⟩

/-- the slope `κ(s) = 9 s² + 2 s (1 - 3s)₊` -/
noncomputable def kap (s : ℝ) : ℝ := 9 * s ^ 2 + 2 * s * max 0 (1 - 3 * s)

lemma kap_small {s : ℝ} (h : s ≤ 1 / 3) : kap s = 3 * s ^ 2 + 2 * s := by
  rw [kap, max_eq_right (by linarith)]; ring
lemma kap_large {s : ℝ} (h : 1 / 3 ≤ s) : kap s = 9 * s ^ 2 := by
  rw [kap, max_eq_left (by linarith)]; ring

lemma kap_lt {p s : ℝ} (hp : 0 ≤ p) (h : p < s) : kap p < kap s := by
  rcases le_total s (1 / 3) with h1 | h1
  · rw [kap_small h1, kap_small (h.le.trans h1)]; nlinarith
  · rcases le_total p (1 / 3) with h2 | h2
    · rw [kap_small h2, kap_large h1]
      rcases h2.eq_or_lt with h3 | h3
      · nlinarith
      · nlinarith
    · rw [kap_large h2, kap_large h1]; nlinarith

/-- the part of the energy density on one hexagon that is not controlled by the mean square -/
noncomputable def hexD (x y z u : ℝ) : ℝ := 2 * u + (x ^ 4 + y ^ 4 + z ^ 4)

lemma hexD_le (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * p ^ 2)
    {u : ℝ} (hu : u ≤ x * y * z) : hexD x y z u ≤ kap p * p ^ 2 := by
  have h2 : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = 9 * p ^ 4 := by rw [h]; ring
  have h1 := newton hp hx hy hz h
  have h0 : 0 ≤ x * y * z := by positivity
  rcases hp.eq_or_lt with rfl | hp'
  · have e1 : x = 0 := by have : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
                          exact pow_eq_zero_iff two_ne_zero |>.1 this
    have e2 : y = 0 := by have : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
                          exact pow_eq_zero_iff two_ne_zero |>.1 this
    have e3 : z = 0 := by have : z ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
                          exact pow_eq_zero_iff two_ne_zero |>.1 this
    subst e1 e2 e3
    simp only [mul_zero] at hu
    unfold hexD; norm_num; linarith
  have h3 := amgm hp' hx hy hz h
  unfold hexD
  rcases le_total p (1 / 3) with h4 | h4
  · rw [kap_small h4]
    have h5 : x * y * z * (1 - 3 * p) ≤ p ^ 3 * (1 - 3 * p) := mul_le_mul_of_nonneg_right h3 (by linarith)
    nlinarith
  · rw [kap_large h4]
    have h5 : 0 ≤ x * y * z * (3 * p - 1) := mul_nonneg h0 (by linarith)
    nlinarith

lemma hexD_eq_small (hp : 0 < p) (h13 : p < 1 / 3) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * p ^ 2) {u : ℝ} (hu : u ≤ x * y * z) (he : hexD x y z u = kap p * p ^ 2) :
    x = p ∧ y = p ∧ z = p ∧ u = p ^ 3 := by
  have h2 : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = 9 * p ^ 4 := by rw [h]; ring
  have h1 := newton hp.le hx hy hz h
  have h3 := amgm hp hx hy hz h
  rw [kap_small h13.le, hexD] at he
  have h5 : p ^ 3 * (1 - 3 * p) ≤ x * y * z * (1 - 3 * p) := by nlinarith
  have h6 : p ^ 3 ≤ x * y * z := le_of_mul_le_mul_right h5 (by linarith)
  have h7 := le_antisymm h3 h6
  obtain ⟨a, b, c⟩ := amgm_eq hp hx hy hz h h7
  refine ⟨a, b, c, ?_⟩
  rw [a, b, c] at he; nlinarith

lemma hexD_eq_large (h13 : 1 / 3 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * p ^ 2) {u : ℝ} (hu : u ≤ x * y * z) (he : hexD x y z u = kap p * p ^ 2) :
    x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + x ^ 2 * z ^ 2 = 0 := by
  have h2 : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = 9 * p ^ 4 := by rw [h]; ring
  have h0 : 0 ≤ x * y * z := by positivity
  have h1 := newton (by linarith) hx hy hz h
  rw [kap_large h13.le, hexD] at he
  have h5 : x * y * z * (3 * p - 1) ≤ 0 := by nlinarith
  have h6 : x * y * z = 0 := by
    by_contra hne
    have : 0 < x * y * z := lt_of_le_of_ne h0 (Ne.symm hne)
    nlinarith
  have h7 : 0 ≤ x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + x ^ 2 * z ^ 2 := by positivity
  nlinarith

end three

/-! ### Hexagons in the plane -/

/-- `ω = e^{2πi/3}` -/
noncomputable def om : ℂ := ζ ^ 4
lemma om_cube : om ^ 3 = 1 := by rw [om, ← pow_mul]; exact ζ_pow_twelve
lemma om_ne_zero : om ≠ 0 := pow_ne_zero _ ζ_ne_zero
lemma om_norm : ‖om‖ = 1 := by rw [om, norm_pow, norm_ζ, one_pow]
lemma om_eq : om = ⟨-1 / 2, √3 / 2⟩ := by
  rw [om, ζ_pow_four, ζ_sq]; apply Complex.ext <;> simp; norm_num
lemma om_sum : 1 + om + om ^ 2 = 0 := by
  have h := sqrt3_sq
  rw [om_eq]; apply Complex.ext <;> simp [sq] <;> nlinarith

/-- the product of the three amplitudes on the triangle `k, ωk, ω²k` -/
noncomputable def tri (a : ℂ → ℂ) (k : ℂ) : ℂ := a k * a (om * k) * a (om ^ 2 * k)

/-- the six points of a hexagon -/
noncomputable def hexPts (k : ℂ) : Finset ℂ := univ.image fun i : Fin 6 => ζ ^ (2 * i.1) * k

lemma hexPts_inj {k : ℂ} (hk : k ≠ 0) : Function.Injective fun i : Fin 6 => ζ ^ (2 * i.1) * k := by
  intro i j h
  have h1 := mul_right_cancel₀ hk h
  have h2 : Dc ⟨2 * i.1, by omega⟩ = Dc ⟨2 * j.1, by omega⟩ := by
    rw [Dc_short _ (by simp only; omega), Dc_short _ (by simp only; omega)]; exact h1
  have h3 := congrArg Fin.val (Dc_injective h2)
  simp only at h3
  exact Fin.ext (by omega)

lemma sum_hexPts {M : Type*} [AddCommMonoid M] {k : ℂ} (hk : k ≠ 0) (f : ℂ → M) :
    ∑ l ∈ hexPts k, f l = f k + f (om * k) + f (om ^ 2 * k) + (f (-k) + f (-(om * k)) + f (-(om ^ 2 * k))) := by
  rw [hexPts, Finset.sum_image fun _ _ _ _ h => hexPts_inj hk h, Fin.sum_univ_six]
  have e0 : ζ ^ (2 * (0 : Fin 6).1) * k = k := by simp
  have e1 : ζ ^ (2 * (1 : Fin 6).1) * k = -(om ^ 2 * k) := by
    have : om ^ 2 = ζ ^ 6 * ζ ^ 2 := by rw [om]; ring
    rw [this, ζ_pow_six]; simp
  have e2 : ζ ^ (2 * (2 : Fin 6).1) * k = om * k := by rw [om]; norm_num
  have e3 : ζ ^ (2 * (3 : Fin 6).1) * k = -k := by
    have : 2 * (3 : Fin 6).1 = 6 := rfl
    rw [this, ζ_pow_six]; ring
  have e4 : ζ ^ (2 * (4 : Fin 6).1) * k = om ^ 2 * k := by rw [om, ← pow_mul]; norm_num
  have e5 : ζ ^ (2 * (5 : Fin 6).1) * k = -(om * k) := by
    have : ζ ^ (2 * (5 : Fin 6).1) = ζ ^ 6 * ζ ^ 4 := by rw [← pow_add]; rfl
    rw [this, ζ_pow_six, om]; ring
  rw [e0, e1, e2, e3, e4, e5]; abel

/-! ### Fields on one circle, in terms of their amplitudes -/

/-- the moments `m₂, m₃, m₄` of a field on the unit circle with amplitudes `a` -/
structure CircBound (a : ℂ → ℂ) (m₂ m₃ m₄ : ℝ) : Prop where
  conj : ∀ k, a (-k) = (starRingEnd ℂ) (a k)
  off : ∀ k, ‖k‖ ≠ 1 → a k = 0
  sum2 : Summable fun k => ‖a k‖ ^ 2
  le2 : ∑' k, ‖a k‖ ^ 2 ≤ m₂
  sum3 : HasSum (fun k => 2 * (tri a k).re) m₃
  le4 : 3 * m₂ ^ 2 - 3 * ∑' k, ‖a k‖ ^ 4 ≤ m₄

/-- the lower bound of the energy as a function of `s = √(m₂/6)` -/
noncomputable def gs (r s : ℝ) : ℝ := 6 * r * s ^ 2 + 54 * s ^ 4 - 12 * s ^ 3 * max 0 (1 - 3 * s)

/-- one third of the squares of the three amplitudes -/
noncomputable def pk (a : ℂ → ℂ) (k : ℂ) : ℝ := √((‖a k‖ ^ 2 + ‖a (om * k)‖ ^ 2 + ‖a (om ^ 2 * k)‖ ^ 2) / 3)

namespace CircBound
variable {a : ℂ → ℂ} {m₂ m₃ m₄ : ℝ} (h : CircBound a m₂ m₃ m₄)
include h

lemma m2_nonneg : 0 ≤ m₂ := (tsum_nonneg fun k => by positivity).trans h.le2

omit h in
lemma pk_sq (k : ℂ) : ‖a k‖ ^ 2 + ‖a (om * k)‖ ^ 2 + ‖a (om ^ 2 * k)‖ ^ 2 = 3 * pk a k ^ 2 := by
  rw [pk, Real.sq_sqrt (by positivity)]; ring

lemma hex_sum {k : ℂ} (hk : k ≠ 0) : ∑ l ∈ hexPts k, ‖a l‖ ^ 2 = 6 * pk a k ^ 2 := by
  have h1 : ∀ k, ‖a (-k)‖ = ‖a k‖ := fun k => by rw [h.conj, RCLike.norm_conj]
  rw [sum_hexPts hk, h1, h1, h1]
  linear_combination 2 * pk_sq (a := a) k

lemma pk_le (k : ℂ) : pk a k ≤ √(m₂ / 6) := by
  refine Real.le_sqrt_of_sq_le ?_
  by_cases hk : k = 0
  · have h0 : a 0 = 0 := h.off 0 (by simp)
    rw [pk, hk]; simp only [mul_zero, h0, norm_zero]
    have := h.m2_nonneg
    norm_num; linarith
  · have h1 := h.sum2.sum_le_tsum (hexPts k) fun _ _ => by positivity
    rw [h.hex_sum hk] at h1
    linarith [h.le2]

lemma summable4 : Summable fun k => ‖a k‖ ^ 4 := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h.sum2.mul_left (∑' k, ‖a k‖ ^ 2))
  have := h.sum2.le_tsum k fun _ _ => by positivity
  calc ‖a k‖ ^ 4 = ‖a k‖ ^ 2 * ‖a k‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)

omit h in
lemma rot {f : ℂ → ℝ} (hf : Summable f) {w : ℂ} (hw : w ≠ 0) :
    Summable (fun k => f (w * k)) ∧ ∑' k, f (w * k) = ∑' k, f k :=
  ⟨(Equiv.mulLeft₀ w hw).summable_iff.2 hf, (Equiv.mulLeft₀ w hw).tsum_eq f⟩

/-- the slack of the hexagon of `k` -/
noncomputable def slack (a : ℂ → ℂ) (s : ℝ) (k : ℂ) : ℝ :=
  kap s * pk a k ^ 2 - hexD ‖a k‖ ‖a (om * k)‖ ‖a (om ^ 2 * k)‖ (tri a k).re

omit h in
lemma tri_le (k : ℂ) : (tri a k).re ≤ ‖a k‖ * ‖a (om * k)‖ * ‖a (om ^ 2 * k)‖ := by
  refine (Complex.re_le_norm _).trans ?_
  rw [tri, norm_mul, norm_mul]

lemma slack_nonneg (k : ℂ) : 0 ≤ slack a (√(m₂ / 6)) k := by
  have h0 : 0 ≤ pk a k := Real.sqrt_nonneg _
  have h1 := hexD_le h0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (pk_sq (a := a) k) (tri_le k)
  have h2 : kap (pk a k) ≤ kap (√(m₂ / 6)) := by
    rcases (h.pk_le k).eq_or_lt with h3 | h3
    · rw [h3]
    · exact (kap_lt h0 h3).le
  unfold slack
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (pk a k))]

lemma slack_hasSum (s : ℝ) : HasSum (slack a s) (kap s * ∑' k, ‖a k‖ ^ 2 - m₃ - 3 * ∑' k, ‖a k‖ ^ 4) := by
  have hw : om ^ 2 ≠ 0 := pow_ne_zero 2 om_ne_zero
  obtain ⟨s1, t1⟩ := rot h.sum2 om_ne_zero
  obtain ⟨s2, t2⟩ := rot h.sum2 hw
  obtain ⟨s3, t3⟩ := rot h.summable4 om_ne_zero
  obtain ⟨s4, t4⟩ := rot h.summable4 hw
  have k1 := ((((h.sum2.hasSum.add (t1 ▸ s1.hasSum)).add (t2 ▸ s2.hasSum)).mul_left (kap s / 3)).sub h.sum3).sub
    ((h.summable4.hasSum.add (t3 ▸ s3.hasSum)).add (t4 ▸ s4.hasSum))
  have e : slack a s = fun k => kap s / 3 * (‖a k‖ ^ 2 + ‖a (om * k)‖ ^ 2 + ‖a (om ^ 2 * k)‖ ^ 2) - 2 * (tri a k).re
      - (‖a k‖ ^ 4 + ‖a (om * k)‖ ^ 4 + ‖a (om ^ 2 * k)‖ ^ 4) := by
    funext k; rw [slack, pk_sq, hexD]; ring
  rw [e]
  convert k1 using 1; ring

/-- the energy in terms of the slacks -/
lemma energy_eq (r : ℝ) : gs r (√(m₂ / 6)) + ∑' k, slack a (√(m₂ / 6)) k + kap (√(m₂ / 6)) * (m₂ - ∑' k, ‖a k‖ ^ 2)
    ≤ r * m₂ - m₃ + m₄ := by
  have h1 := (h.slack_hasSum (√(m₂ / 6))).tsum_eq
  have h2 : √(m₂ / 6) ^ 2 = m₂ / 6 := Real.sq_sqrt (by linarith [h.m2_nonneg])
  have h3 := h.le4
  rw [h1]
  set s := √(m₂ / 6)
  have h4 : m₂ = 6 * s ^ 2 := by linarith
  have h5 : gs r s = r * m₂ + 3 * m₂ ^ 2 - kap s * m₂ := by rw [gs, kap, h4]; ring
  rw [h5]; linarith

lemma kap_nonneg : 0 ≤ kap (√(m₂ / 6)) := by unfold kap; positivity

/-- **Lower bound** in terms of the mean square. -/
theorem lower (r : ℝ) : gs r (√(m₂ / 6)) ≤ r * m₂ - m₃ + m₄ := by
  have h1 := h.energy_eq r
  have h2 : 0 ≤ ∑' k, slack a (√(m₂ / 6)) k := tsum_nonneg h.slack_nonneg
  have h3 := mul_nonneg h.kap_nonneg (sub_nonneg.2 h.le2)
  linarith

/-- Equality forces a single hexagon. -/
theorem equality {r : ℝ} (hm : 0 < m₂) (he : r * m₂ - m₃ + m₄ = gs r (√(m₂ / 6))) :
    ∃ k, ‖k‖ = 1 ∧ a k ≠ 0 ∧ m₂ = ∑ l ∈ hexPts k, ‖a l‖ ^ 2 ∧ pk a k = √(m₂ / 6) ∧
      hexD ‖a k‖ ‖a (om * k)‖ ‖a (om ^ 2 * k)‖ (tri a k).re = kap (√(m₂ / 6)) * √(m₂ / 6) ^ 2 := by
  have h1 := h.energy_eq r
  have hs : 0 < √(m₂ / 6) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 ≤ ∑' k, slack a (√(m₂ / 6)) k := tsum_nonneg h.slack_nonneg
  have h3 := mul_nonneg h.kap_nonneg (sub_nonneg.2 h.le2)
  have hk : 0 < kap (√(m₂ / 6)) := by
    have := kap_lt le_rfl hs
    simpa [kap] using this
  have h4 : ∑' k, slack a (√(m₂ / 6)) k = 0 := by linarith
  have h5 : kap (√(m₂ / 6)) * (m₂ - ∑' k, ‖a k‖ ^ 2) = 0 := by linarith
  have h6 : ∑' k, ‖a k‖ ^ 2 = m₂ := by
    have := (mul_eq_zero.1 h5).resolve_left hk.ne'; linarith
  have h7 : ∀ k, slack a (√(m₂ / 6)) k = 0 := by
    have h8 := (h.slack_hasSum (√(m₂ / 6))).summable.hasSum
    rw [h4] at h8
    exact fun k => congrFun ((hasSum_zero_iff_of_nonneg h.slack_nonneg).1 h8) k
  have h8 : ∃ k, a k ≠ 0 := by
    by_contra hne
    push Not at hne
    simp only [hne, norm_zero] at h6
    norm_num at h6; linarith
  obtain ⟨k, hk0⟩ := h8
  have hk1 : ‖k‖ = 1 := by by_contra h9; exact hk0 (h.off k h9)
  have hkn : k ≠ 0 := by rintro rfl; simp at hk1
  have hp : 0 < pk a k := by
    refine Real.sqrt_pos.2 ?_
    have : 0 < ‖a k‖ := norm_pos_iff.2 hk0
    positivity
  have h9 := h7 k
  rw [slack] at h9
  have h10 := hexD_le hp.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (pk_sq (a := a) k) (tri_le k)
  have h11 : pk a k = √(m₂ / 6) := by
    refine (h.pk_le k).eq_or_lt.resolve_right fun h12 => ?_
    have h13 := mul_lt_mul_of_pos_right (kap_lt hp.le h12) (pow_pos hp 2)
    linarith
  refine ⟨k, hk1, hk0, ?_, h11, ?_⟩
  · rw [h.hex_sum hkn, h11, Real.sq_sqrt (by linarith)]; ring
  · rw [h11] at h9; linarith

end CircBound

/-! ### Minimization over `s` -/

/-- `r` as a function of the amplitude of the hexagon -/
noncomputable def rh (t : ℝ) : ℝ := 3 * t - 30 * t ^ 2
/-- the energy of the hexagon -/
noncomputable def eh1 (t : ℝ) : ℝ := 6 * t ^ 3 * (1 - 15 * t)

lemma gs_small {r s : ℝ} (h : s ≤ 1 / 3) : gs r s = 6 * r * s ^ 2 - 12 * s ^ 3 + 90 * s ^ 4 := by
  rw [gs, max_eq_right (by linarith)]; ring
lemma gs_large {r s : ℝ} (h : 1 / 3 ≤ s) : gs r s = 6 * r * s ^ 2 + 54 * s ^ 4 := by
  rw [gs, max_eq_left (by linarith)]; ring

lemma hex_id (s t : ℝ) : 6 * rh t * s ^ 2 - 12 * s ^ 3 + 90 * s ^ 4
    = eh1 t + 6 * (s - t) ^ 2 * (15 * s ^ 2 + (30 * t - 2) * s + t * (15 * t - 1)) := by rw [rh, eh1]; ring
lemma stripe_id (r s : ℝ) : 6 * r * s ^ 2 + 54 * s ^ 4 = -(r ^ 2 / 6) + 54 * (s ^ 2 + r / 18) ^ 2 := by ring
lemma compare_id (t : ℝ) : eh1 t - -(rh t ^ 2 / 6) = 3 / 2 * t ^ 2 * (1 - 16 * t + 40 * t ^ 2) := by rw [rh, eh1]; ring

/-- the amplitude `(4 + √6)/20` at which hexagons and stripes have the same energy -/
noncomputable def ts : ℝ := (4 + √6) / 20
lemma sqrt6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
lemma ts_bounds : 0.322 < ts ∧ ts < 0.323 := by
  have h1 : (2.44 : ℝ) < √6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √6 < (2.45 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold ts; constructor <;> linarith
lemma ts_eq : 1 - 16 * ts + 40 * ts ^ 2 = 0 := by unfold ts; nlinarith [sqrt6]
lemma rh_ts : rh ts = -((21 + 9 * √6) / 20) := by unfold rh ts; nlinarith [sqrt6]

lemma hex_nonneg {s t : ℝ} (ht : 1 / 15 ≤ t) (hs : 0 ≤ s) : eh1 t ≤ 6 * rh t * s ^ 2 - 12 * s ^ 3 + 90 * s ^ 4 := by
  rw [hex_id]
  have : 0 ≤ 15 * s ^ 2 + (30 * t - 2) * s + t * (15 * t - 1) := by
    have h1 : 0 ≤ (30 * t - 2) * s := mul_nonneg (by linarith) hs
    have h2 : 0 ≤ t * (15 * t - 1) := mul_nonneg (by linarith) (by linarith)
    positivity
  have : 0 ≤ 6 * (s - t) ^ 2 * (15 * s ^ 2 + (30 * t - 2) * s + t * (15 * t - 1)) := by positivity
  linarith

lemma hex_unique {s t : ℝ} (ht : 1 / 15 ≤ t) (hs : 0 ≤ s) (h : 6 * rh t * s ^ 2 - 12 * s ^ 3 + 90 * s ^ 4 = eh1 t) :
    s = t ∨ (s = 0 ∧ t = 1 / 15) := by
  rw [hex_id] at h
  have h0 : 6 * (s - t) ^ 2 * (15 * s ^ 2 + (30 * t - 2) * s + t * (15 * t - 1)) = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h1 | h1
  · left; have := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 h1).resolve_left (by norm_num)); linarith
  · right
    have h2 : 0 ≤ (30 * t - 2) * s := mul_nonneg (by linarith) hs
    have h3 : 0 ≤ t * (15 * t - 1) := mul_nonneg (by linarith) (by linarith)
    have h4 : s = 0 := by
      have : s ^ 2 = 0 := by nlinarith [sq_nonneg s]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    refine ⟨h4, ?_⟩
    have h5 : t * (15 * t - 1) = 0 := by nlinarith [sq_nonneg s]
    rcases mul_eq_zero.1 h5 with h6 | h6 <;> linarith

lemma eh1_nonpos {t : ℝ} (ht : 1 / 15 ≤ t) : eh1 t ≤ 0 := by
  unfold eh1; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- hexagons beat stripes for `1/15 ≤ t < (4+√6)/20` (if `r ≤ 0`) -/
lemma compare_lt {t : ℝ} (h1 : 1 / 10 ≤ t) (h2 : t < ts) : eh1 t < -(rh t ^ 2 / 6) := by
  have h3 := ts_eq
  have h4 := ts_bounds
  have h5 : 1 - 16 * t + 40 * t ^ 2 < 0 := by nlinarith
  have h6 : 3 / 2 * t ^ 2 * (1 - 16 * t + 40 * t ^ 2) < 0 := mul_neg_of_pos_of_neg (by positivity) h5
  linarith [compare_id t]
lemma compare_eq : eh1 ts = -(rh ts ^ 2 / 6) := by have := compare_id ts; rw [ts_eq] at this; linarith
lemma compare_gt {t : ℝ} (h2 : ts < t) : -(rh t ^ 2 / 6) < eh1 t := by
  have h3 := ts_eq
  have h4 := ts_bounds
  have h5 : 0 < 1 - 16 * t + 40 * t ^ 2 := by nlinarith
  have h6 : 0 < 3 / 2 * t ^ 2 * (1 - 16 * t + 40 * t ^ 2) := mul_pos (by nlinarith) h5
  linarith [compare_id t]

/-- **Minimum of `g`, hexagonal range.** -/
theorem gs_hex {t s : ℝ} (h1 : 1 / 15 ≤ t) (h2 : t < ts) (hs : 0 ≤ s) :
    eh1 t ≤ gs (rh t) s ∧ (gs (rh t) s = eh1 t → (s = t ∨ (s = 0 ∧ t = 1 / 15)) ∧ s < 1 / 3) := by
  have h4 := ts_bounds
  rcases lt_or_ge s (1 / 3) with h3 | h3
  · rw [gs_small h3.le]; exact ⟨hex_nonneg h1 hs, fun h => ⟨hex_unique h1 hs h, h3⟩⟩
  · have key : eh1 t < gs (rh t) s := by
      rw [gs_large h3]
      rcases le_total t (1 / 10) with h5 | h5
      · have h6 : 0 ≤ rh t := by unfold rh; nlinarith
        have h7 := eh1_nonpos h1
        have : 0 < 54 * s ^ 4 := by positivity
        have : 0 ≤ 6 * rh t * s ^ 2 := by positivity
        linarith
      · have := compare_lt h5 h2
        rw [stripe_id]; nlinarith [sq_nonneg (s ^ 2 + rh t / 18)]
    exact ⟨key.le, fun h => absurd h key.ne'⟩

/-- **Minimum of `g`, stripes.** -/
theorem gs_stripe {t s : ℝ} (h2 : ts < t) (hs : 0 ≤ s) :
    -(rh t ^ 2 / 6) ≤ gs (rh t) s ∧ (gs (rh t) s = -(rh t ^ 2 / 6) → s ^ 2 = -rh t / 18 ∧ 1 / 3 < s) := by
  have h4 := ts_bounds
  have h1 : 1 / 15 ≤ t := by linarith
  have h5 : rh t < -2 := by unfold rh; nlinarith
  rcases le_or_gt s (1 / 3) with h3 | h3
  · have key : -(rh t ^ 2 / 6) < gs (rh t) s := by
      rw [gs_small h3]; exact (compare_gt h2).trans_le (hex_nonneg h1 hs)
    exact ⟨key.le, fun h => absurd h key.ne'⟩
  · rw [gs_large h3.le, stripe_id]
    refine ⟨by nlinarith [sq_nonneg (s ^ 2 + rh t / 18)], fun h => ⟨?_, h3⟩⟩
    have : (s ^ 2 + rh t / 18) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff two_ne_zero |>.1 this
    linarith

/-- **Minimum of `g`, coexistence.** -/
theorem gs_coexist {s : ℝ} (hs : 0 ≤ s) :
    -(rh ts ^ 2 / 6) ≤ gs (rh ts) s ∧
      (gs (rh ts) s = -(rh ts ^ 2 / 6) → (s = ts ∧ s < 1 / 3) ∨ (s ^ 2 = -rh ts / 18 ∧ 1 / 3 < s)) := by
  have h4 := ts_bounds
  have h1 : 1 / 15 ≤ ts := by linarith
  have h5 : rh ts < -2 := by unfold rh; nlinarith
  rcases le_or_gt s (1 / 3) with h3 | h3
  · rw [gs_small h3, ← compare_eq]
    refine ⟨hex_nonneg h1 hs, fun h => Or.inl ?_⟩
    rcases hex_unique h1 hs h with h6 | ⟨_, h6⟩
    · exact ⟨h6, by linarith⟩
    · linarith
  · rw [gs_large h3.le, stripe_id]
    refine ⟨by nlinarith [sq_nonneg (s ^ 2 + rh ts / 18)], fun h => Or.inr ⟨?_, h3⟩⟩
    have : (s ^ 2 + rh ts / 18) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff two_ne_zero |>.1 this
    linarith

/-- **Minimum of `g`, zero.** -/
theorem gs_zero {r s : ℝ} (hr : 1 / 15 < r) (hs : 0 ≤ s) : 0 ≤ gs r s ∧ (gs r s = 0 → s = 0) := by
  have key : 0 < s → 0 < gs r s := by
    intro hs'
    rcases le_total s (1 / 3) with h3 | h3
    · rw [gs_small h3]
      have : 0 < r - 2 * s + 15 * s ^ 2 := by nlinarith [sq_nonneg (15 * s - 1)]
      have := mul_pos (mul_pos (by norm_num : (0:ℝ) < 6) (pow_pos hs' 2)) this
      nlinarith
    · rw [gs_large h3]; positivity
  rcases hs.eq_or_lt with h | h
  · subst h; exact ⟨by simp [gs], fun _ => rfl⟩
  · exact ⟨(key h).le, fun h' => absurd h' (key h).ne'⟩

/-- the amplitude `t(r) = (1 + √(1 - 40r/3))/20` -/
noncomputable def tHex (r : ℝ) : ℝ := (1 + √(1 - 40 * r / 3)) / 20

lemma rh_tHex {r : ℝ} (h : r ≤ 3 / 40) : rh (tHex r) = r := by
  have h1 : √(1 - 40 * r / 3) ^ 2 = 1 - 40 * r / 3 := Real.sq_sqrt (by linarith)
  rw [rh, tHex]; nlinarith

lemma tHex_lt {r r' : ℝ} (h : r ≤ 3 / 40) (hr : r' < r) : tHex r < tHex r' := by
  unfold tHex
  have := Real.sqrt_lt_sqrt (show 0 ≤ 1 - 40 * r / 3 by linarith) (show 1 - 40 * r / 3 < 1 - 40 * r' / 3 by linarith)
  linarith

lemma tHex_fifteenth : tHex (1 / 15) = 1 / 15 := by
  unfold tHex
  have : (1 : ℝ) - 40 * (1 / 15) / 3 = (1 / 3) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]; norm_num

lemma tHex_rh {t : ℝ} (ht : 1 / 20 ≤ t) : tHex (rh t) = t := by
  unfold tHex rh
  have : (1 : ℝ) - 40 * (3 * t - 30 * t ^ 2) / 3 = (20 * t - 1) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by linarith)]; ring

lemma tHex_ts : tHex (-((21 + 9 * √6) / 20)) = ts := by
  rw [← rh_ts]; exact tHex_rh (by linarith [ts_bounds.1])

end Dodecagonal
