import Dodecagonal.CertR

/-! # Valid data give a certificate -/

namespace Dodecagonal
open Polynomial Cir ZP

namespace Raw
variable {R : Raw}

lemma ev_rr : ev (2, 1) = rr := ev_r
lemma ev_2r : ev (4, 2) = 2 * rr := by simp only [ev, rr]; push_cast; ring
lemma ev_1r : ev (3, 1) = 1 + rr := by simp only [ev, rr]; push_cast; ring
lemma r_inv : 1 / rr = 2 - √3 := by
  rw [div_eq_iff rr_pos.ne', rr]; linear_combination s3
lemma ev_E1 : ev (-1, 1) = rr / 1 - 3 := by simp only [ev, rr]; push_cast; ring
lemma ev_E2 : ev (-1, -1) = 1 / rr - 3 := by rw [r_inv]; simp only [ev]; push_cast; ring
lemma ev_ri : ev (-2, 1) = -(1 / rr) := by rw [r_inv]; simp only [ev]; push_cast; ring
lemma ev_1 : ev (1, 0) = 1 := by rw [ev_int]; norm_num

lemma P_one (a : Z3) : P [a] = C (ev a) := by simp [P]

/-- three vectors of one length -/
lemma three_of {E : Z3} {l : List Z3} {h g : Z3} {r ρ : ℝ} (hr : 0 < r) (eh : ev h = r) (eh2 : ev g = 2 * r) (hE : ev E = ρ / r - 3)
    {T : ℤ} (hk : peq (tri E (pcomp g h l)) [(T, 0)] = true) {Q : Type} [CommRing Q] [Algebra ℝ Q] {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q}
    (h1 : z₁ * w₁ = algebraMap ℝ Q r) (h2 : z₂ * w₂ = algebraMap ℝ Q r) (h3 : z₃ * w₃ = algebraMap ℝ Q r) (h4 : z₄ * w₄ = algebraMap ℝ Q ρ)
    (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    aeval ((z₁ + z₂) * (w₁ + w₂)) (P l) + aeval ((z₁ + z₃) * (w₁ + w₃)) (P l) + aeval ((z₂ + z₃) * (w₂ + w₃)) (P l) = algebraMap ℝ Q (T : ℝ) := by
  have k := P_eq hk
  rw [← tri_spec, P_one, ev_int] at k
  have := three_identity (T := (T : ℝ)) hr h1 h2 h3 h4 hz hw hE k
  have e : (P (pcomp g h l)).comp (C (1 / r) * X - 2) = P l := by
    rw [P_comp, comp_assoc, eh, eh2]
    have : (C (2 * r) + C r * X : ℝ[X]).comp (C (1 / r) * X - 2) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      have h5 : (C r * C (1 / r) : ℝ[X]) = 1 := by rw [← C_mul, mul_one_div_cancel hr.ne', C_1]
      rw [C_mul, show (C 2 : ℝ[X]) = 2 from map_ofNat C 2]
      linear_combination X * h5
    rw [this, comp_X]
  rwa [e] at this

/-- the coefficients `κ` -/
noncomputable def kf (l : List Z3) (m : ℕ) : ℝ := gf (kap l) m
lemma kf_eq (l : List Z3) (m : ℕ) (hm : m ≠ 0) : kf l m = -2 * gf l (2 * m) := by
  have h : gf (psmul (-2, 0) (evs l)) m = -2 * gf l (2 * m) := by
    rw [← gf_evs]
    have : ∀ (l : List Z3) (m : ℕ), gf (psmul (-2, 0) l) m = -2 * gf l m := by
      intro l
      induction l with
      | nil => intro m; simp [psmul, gf_nil]
      | cons a l ih =>
        intro m
        cases m with
        | zero => rw [psmul, gf_zero, gf_zero, ev_mul, ev_int]; push_cast; ring
        | succ m => rw [psmul, gf_succ, gf_succ, ih]
    exact this _ _
  rw [← h, kf, kap]
  cases m with
  | zero => exact absurd rfl hm
  | succ m =>
    rcases psmul (-2, 0) (evs l) with _ | ⟨a, t⟩
    · simp
    · simp only [gf_succ]
lemma kf_zero (l : List Z3) : kf l 0 = 0 := by
  rw [kf, kap]
  rcases psmul (-2, 0) (evs l) with _ | ⟨a, t⟩
  · simp [gf_nil]
  · simp [gf_zero, ev_zero]

/-- the hypothesis on `g` of `equal_identity` -/
lemma cheb_of {g c : List Z3} {M : ℕ} {h : Z3} {r : ℝ} (hr : 0 < r) (eh : ev h = 2 * r) (hk : peq (pcomp h h g) (chb c) = true) (hl : c.length ≤ 2 * M) :
    P g = ∑ m ∈ Finset.range M, (C (gf c (2 * m)) * (Chebyshev.T ℝ (2 * m : ℕ)).comp (C (1 / (2 * r)) * X - 1)
      + C (gf c (2 * m + 1)) * (Chebyshev.T ℝ (2 * m + 1 : ℕ)).comp (C (1 / (2 * r)) * X - 1)) := by
  have k := P_eq hk
  rw [P_comp, eh, chb_spec, fsum_range _ _ hl, sum_even_odd] at k
  have k2 := congrArg (fun p => p.comp (C (1 / (2 * r)) * X - 1)) k
  simp only [comp_assoc, Polynomial.sum_comp, add_comp, mul_comp, C_comp, X_comp] at k2
  have : (C (2 * r) + C (2 * r) * (C (1 / (2 * r)) * X - 1) : ℝ[X]) = X := by
    have h5 : (C (2 * r) * C (1 / (2 * r)) : ℝ[X]) = 1 := by rw [← C_mul, mul_one_div_cancel (by positivity), C_1]
    linear_combination X * h5
  rw [this, comp_X] at k2
  rw [k2]

lemma P_D (R : Raw) : P R.Du = (P R.hD).comp (X + C (1 + rr)) := by
  rw [Du, P_comp, ev_1r, ev_1, C_1, one_mul, add_comm]
lemma P_d (R : Raw) : P R.du = (P R.dl).comp (X + C (1 + rr)) := by
  rw [du, P_comp, ev_1r, ev_1, C_1, one_mul, add_comm]

lemma hS_eq (h : R.ckS = true) : P R.gS = P R.hD + (C rr - C (1 / 4) * (X - C (1 + rr)) ^ 2) * P R.dl := by
  have k := P_eq h
  rw [P_smul, P_add, P_smul, P_mul] at k
  have e : P [(-4, -2), (6, 2), (-1, 0)] = 4 * C rr - (X - C (1 + rr)) ^ 2 := by
    simp only [P, ev]; push_cast
    have h3 : (C √3 * C √3 : ℝ[X]) = 3 := by rw [← C_mul, s3]; exact map_ofNat C 3
    simp only [rr, map_add, map_mul, map_neg, map_one, map_zero, map_ofNat]
    linear_combination (1 : ℝ[X]) * h3
  rw [e, ev_int] at k
  have h4 : (C ((4 : ℤ) : ℝ) : ℝ[X]) = 4 := by push_cast; exact map_ofNat C 4
  have h5 : (4 * C (1 / 4) : ℝ[X]) = 1 := by rw [show (4 : ℝ[X]) = C 4 from (map_ofNat C 4).symm, ← C_mul]; norm_num
  rw [h4] at k
  have h6 : (4 : ℝ[X]) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h6
  linear_combination k + ((X - C (1 + rr)) ^ 2 * P R.dl) * h5

lemma hC_eq (h : R.ckC = true) : P R.hC = C (R.T : ℝ) - mirror rr (P R.Du) := by
  have k := P_eq h
  rw [P_add, mir_spec, P_one, ev_int] at k
  rw [← k, rr]; ring

lemma hE_eq (h : peq (psmul (2, 0) (chb (evs R.cm))) (pcomp (4, 2) (4, 2) (padd (psmul (2, 0) (evs R.Du)) (pmul [(8, 4), (-1, 0)] (evs R.du)))) = true)
    {M : ℕ} (hl : (evs R.cm).length ≤ M) :
    ∑ m ∈ Finset.range M, C (gf R.cm (2 * m)) * (Chebyshev.T ℝ m).comp (C (1 / (2 * rr)) * X - 1) = P (evs R.Du) + 2 * (C rr - C (1 / 4) * X) * P (evs R.du) := by
  have k := P_eq h
  rw [P_smul, chb_spec, fsum_range _ _ hl, P_comp, ev_2r, P_add, P_smul, P_mul] at k
  have k2 := congrArg (fun p => p.comp (C (1 / (2 * rr)) * X - 1)) k
  simp only [comp_assoc, Polynomial.sum_comp, add_comp, mul_comp, C_comp, X_comp, gf_evs] at k2
  have : (C (2 * rr) + C (2 * rr) * (C (1 / (2 * rr)) * X - 1) : ℝ[X]) = X := by
    have hr := rr_pos
    have h5 : (C (2 * rr) * C (1 / (2 * rr)) : ℝ[X]) = 1 := by rw [← C_mul, mul_one_div_cancel (by positivity), C_1]
    linear_combination X * h5
  rw [this] at k2
  simp only [comp_X] at k2
  have e : P [(8, 4), (-1, 0)] = 4 * C rr - X := by
    simp only [P, ev]; push_cast
    simp only [rr, map_add, map_mul, map_neg, map_one, map_zero, map_ofNat]; ring
  rw [e, ev_int] at k2
  have h2 : (C ((2 : ℤ) : ℝ) : ℝ[X]) = 2 := by push_cast; exact map_ofNat C 2
  have h5 : (4 * C (1 / 4) : ℝ[X]) = 1 := by rw [show (4 : ℝ[X]) = C 4 from (map_ofNat C 4).symm, ← C_mul]; norm_num
  rw [h2] at k2
  have h6 : (2 : ℝ[X]) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h6
  linear_combination k2 + X * P (evs R.du) * h5

lemma pow_of {k b l : List Z3} {M : ℕ} (hk : peq (pcomp (0, 0) (4, 0) k) (pows b l [(1, 0)]) = true) (hl : l.length ≤ M) :
    P k = ∑ m ∈ Finset.range M, C (gf l m) * ((P b).comp (C (1 / 4) * X)) ^ m := by
  have k := P_eq hk
  rw [P_comp, pows_spec b l _ 0 (by rw [P_one, ev_1, C_1, pow_zero]), fsum_range _ _ hl] at k
  have k2 := congrArg (fun p => p.comp (C (1 / 4) * X)) k
  simp only [comp_assoc, Polynomial.sum_comp, add_comp, mul_comp, C_comp, X_comp, pow_comp, zero_add] at k2
  have : (C (ev (0, 0)) + C (ev (4, 0)) * (C (1 / 4) * X) : ℝ[X]) = X := by
    have h5 : (C (ev (4, 0)) * C (1 / 4) : ℝ[X]) = 1 := by rw [← C_mul, ev_int]; norm_num
    rw [ev_zero, C_0]
    linear_combination X * h5
  rw [this, comp_X] at k2
  exact k2

lemma psd2x2 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c * c ≤ a * b) (x y : ℝ) : 0 ≤ a * x ^ 2 + 2 * c * (x * y) + b * y ^ 2 := by
  rcases eq_or_lt_of_le ha with h0 | h0
  · subst h0
    have : c = 0 := by nlinarith [mul_self_nonneg c]
    subst this; nlinarith [mul_nonneg hb (sq_nonneg y)]
  · have : a * (a * x ^ 2 + 2 * c * (x * y) + b * y ^ 2) = (a * x + c * y) ^ 2 + (a * b - c * c) * y ^ 2 := by ring
    have h2 : 0 ≤ a * (a * x ^ 2 + 2 * c * (x * y) + b * y ^ 2) := by
      rw [this]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right h2 h0

lemma psdL_spec : ∀ (A B C : List Z3), psdL A B C = true → ∀ (m : ℕ) (x y : ℝ), 0 ≤ gf A m * x ^ 2 + 2 * gf C m * (x * y) + gf B m * y ^ 2
  | [], [], [], _, m, x, y => by simp [gf_nil]
  | a :: A, b :: B, c :: C, h, m, x, y => by
    simp only [psdL, Bool.and_eq_true] at h
    cases m with
    | succ m => simp only [gf_succ]; exact psdL_spec A B C h.2 m x y
    | zero =>
      have h1 := ev_nn h.1.1.1
      have h2 := ev_nn h.1.1.2
      have h3 := ev_nn h.1.2
      simp only [ev_add, ev_mul, ev_neg] at h3
      simp only [gf_zero]
      exact psd2x2 h1 h2 (by linarith) x y
  | [], [], _ :: _, h, _, _, _ => by simp [psdL] at h
  | [], _ :: _, _, h, _, _, _ => by simp [psdL] at h
  | _ :: _, [], _, h, _, _, _ => by simp [psdL] at h
  | _ :: _, _ :: _, [], h, _, _, _ => by simp [psdL] at h

/-- the cut-off -/
noncomputable def cc : ℝ[X] := C (1 / (cut.Lc : ℝ)) * P cut.cl
lemma cc_eval (τ : ℝ) : cc.eval τ = pv cut.cl τ / cut.Lc := by
  rw [cc, eval_mul, eval_C, pv]; ring
lemma cc0 : cc.eval 0 = 1 := by
  have h : zeq (pev (0, 0) cut.cl) (cut.Lc, 0) = true := by decide +kernel
  have := zeq_ev h
  rw [ev_pev, ev_zero, ev_int] at this
  have h2 : (cut.Lc : ℝ) ≠ 0 := by
    have : cut.Lc ≠ 0 := by decide +kernel
    exact_mod_cast this
  rw [cc, eval_mul, eval_C, this]; field_simp
lemma cc1 : cc.eval 1 = 0 := by
  have h : zeq (pev (1, 0) cut.cl) (0, 0) = true := by decide +kernel
  have := zeq_ev h
  rw [ev_pev, ev_1, ev_zero] at this
  rw [cc, eval_mul, eval_C, this, mul_zero]
lemma ccr : cc.eval rr = 0 := by
  have h : zeq (pev (2, 1) cut.cl) (0, 0) = true := by decide +kernel
  have := zeq_ev h
  rw [ev_pev, ev_rr, ev_zero] at this
  rw [cc, eval_mul, eval_C, this, mul_zero]

lemma sum3 (M : ℕ) (a b c : ℕ → ℝ) (x y : ℝ) : (∑ m ∈ Finset.range M, a m) * x ^ 2 + (∑ m ∈ Finset.range M, b m) * y ^ 2 + 2 * (∑ m ∈ Finset.range M, c m) * (x * y)
    = ∑ m ∈ Finset.range M, (a m * x ^ 2 + b m * y ^ 2 + 2 * c m * (x * y)) := by
  simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

lemma ev_row (z : Z3) (a b c : List Z3) : ev (row z a b c) = 2 * (P a).eval (ev z) + 2 * (P b).eval (ev z) + 4 * (P c).eval (ev z) := by
  simp only [row, ev_add, ev_mul, ev_pev, ev_int]; push_cast; ring

lemma id_equal {g c : List Z3} {M : ℕ} {h : Z3} {T : ℤ} {r : ℝ} (hr : 0 < r) (eh : ev h = 2 * r)
    (hk : (peq (pcomp h h g) (chb c) && zeq (alt c) (T, 0) && decide (c.length ≤ 2 * M)) = true)
    {Q : Type} [CommRing Q] [Algebra ℝ Q] {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q}
    (h1 : z₁ * w₁ = algebraMap ℝ Q r) (h2 : z₂ * w₂ = algebraMap ℝ Q r) (h3 : z₃ * w₃ = algebraMap ℝ Q r) (h4 : z₄ * w₄ = algebraMap ℝ Q r)
    (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    aeval ((z₁ + z₂) * (w₁ + w₂)) (P g) + aeval ((z₁ + z₃) * (w₁ + w₃)) (P g) + aeval ((z₁ + z₄) * (w₁ + w₄)) (P g)
      + aeval ((z₁ + z₂) * (w₁ + w₂)) (cc ^ 2) * ∑ m ∈ Finset.range M, algebraMap ℝ Q (kf c m / 2) * RemM (algebraMap ℝ Q (1 / r) ^ 2) (algebraMap ℝ Q (1 / 2)) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m
      + aeval ((z₁ + z₃) * (w₁ + w₃)) (cc ^ 2) * ∑ m ∈ Finset.range M, algebraMap ℝ Q (kf c m / 2) * RemM (algebraMap ℝ Q (1 / r) ^ 2) (algebraMap ℝ Q (1 / 2)) z₁ z₃ z₂ z₄ w₁ w₃ w₂ w₄ m
      + aeval ((z₁ + z₄) * (w₁ + w₄)) (cc ^ 2) * ∑ m ∈ Finset.range M, algebraMap ℝ Q (kf c m / 2) * RemM (algebraMap ℝ Q (1 / r) ^ 2) (algebraMap ℝ Q (1 / 2)) z₁ z₄ z₂ z₃ w₁ w₄ w₂ w₃ m
      = algebraMap ℝ Q (T : ℝ) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  have e := zeq_ev hk.1.2
  rw [ev_int, alt_spec c M hk.2] at e
  rw [← e]
  exact equal_identity hr h1 h2 h3 h4 hz hw (kf_eq c) (by rw [eval_pow, cc0, one_pow]) (cheb_of hr eh hk.1.1 hk.2)

lemma id_mix (v : R.Valid) {Q : Type} [CommRing Q] [Algebra ℝ Q] {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q}
    (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = algebraMap ℝ Q rr) (h4 : z₄ * w₄ = algebraMap ℝ Q rr)
    (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    aeval ((z₁ + z₂) * (w₁ + w₂)) (P R.hC) + aeval ((z₁ + z₃) * (w₁ + w₃)) (P R.gS) + aeval ((z₁ + z₄) * (w₁ + w₄)) (P R.gS)
      - algebraMap ℝ Q (1 / 4) * aeval ((z₁ + z₃) * (w₁ + w₃)) (P R.dl) * ((w₁ * z₃ - z₁ * w₃) * (w₂ * z₄ - z₂ * w₄))
      - algebraMap ℝ Q (1 / 4) * aeval ((z₁ + z₄) * (w₁ + w₄)) (P R.dl) * ((w₁ * z₄ - z₁ * w₄) * (w₂ * z₃ - z₂ * w₃))
      + aeval ((z₁ + z₂) * (w₁ + w₂)) (cc ^ 2) * ∑ m ∈ Finset.range R.M, algebraMap ℝ Q (kf R.cm m / 2) * RemM (algebraMap ℝ Q (1 / rr)) (algebraMap ℝ Q (1 / 2)) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m
      = algebraMap ℝ Q (R.T : ℝ) := by
  have hm := v.m
  simp only [ckm, Bool.and_eq_true, decide_eq_true_eq] at hm
  have key := mixed_identity rr_pos h1 h2 h3 h4 hz hw (Do := P (ods R.Du)) (δo := P (ods R.du)) (kf_eq R.cm) (p := cc ^ 2) (by rw [eval_pow, cc0, one_pow]) (hE_eq hm.1 hm.2) (R.T : ℝ)
  rw [← P_split, ← P_split, ← hC_eq v.C] at key
  have hh : 2 * algebraMap ℝ Q (1 / 2) = 1 := half_eq (Q := Q)
  have a1 : ∀ z w y x : Q, z * w = 1 → y * x = algebraMap ℝ Q rr → ∀ F : ℝ[X], aeval ((z + y) * (w + x)) F = aeval (z * x + w * y) (F.comp (X + C (1 + rr))) := by
    intro z w y x k1 k2 F
    rw [aeval_comp]
    congr 2
    simp only [map_add, aeval_X, aeval_C, map_one]
    linear_combination k1 + k2
  have a2 : (P R.gS).comp (X + C (1 + rr)) = P R.Du + (C rr - C (1 / 4) * X ^ 2) * P R.du := by
    rw [hS_eq v.S, P_D, P_d]
    simp only [add_comp, mul_comp, sub_comp, pow_comp, C_comp, X_comp, add_sub_cancel_right]
  rw [a1 z₁ w₁ z₃ w₃ h1 h3, a1 z₁ w₁ z₄ w₄ h1 h4, a1 z₁ w₁ z₃ w₃ h1 h3, a1 z₁ w₁ z₄ w₄ h1 h4, a2, ← P_d]
  simp only [map_add, map_mul, map_sub, map_ofNat] at key ⊢
  generalize aeval (z₁ * w₃ + w₁ * z₃) (P R.Du) = A1 at *
  generalize aeval (z₁ * w₄ + w₁ * z₄) (P R.Du) = A2 at *
  generalize aeval (z₁ * w₃ + w₁ * z₃) (P R.du) = B1 at *
  generalize aeval (z₁ * w₄ + w₁ * z₄) (P R.du) = B2 at *
  generalize aeval (z₁ * w₃ + w₁ * z₃) (C rr) = C1 at *
  generalize aeval (z₁ * w₄ + w₁ * z₄) (C rr) = C2 at *
  generalize aeval (z₁ * w₃ + w₁ * z₃) (C (1 / 4 : ℝ)) = D1 at *
  generalize aeval (z₁ * w₄ + w₁ * z₄) (C (1 / 4 : ℝ)) = D2 at *
  generalize aeval (z₁ * w₃ + w₁ * z₃) (X ^ 2 : ℝ[X]) = E1 at *
  generalize aeval (z₁ * w₄ + w₁ * z₄) (X ^ 2 : ℝ[X]) = E2 at *
  linear_combination key - (A1 + (C1 - D1 * E1) * B1 + A2 + (C2 - D2 * E2) * B2) * hh

/-- the certificate over the reals -/
noncomputable def mkCert (v : R.Valid) : Cert (R.L : ℝ) (R.T : ℝ) := by
  have hw := v.w
  have hY := v.Y
  have hK := v.K
  simp only [ckw, ckY, ckK, Bool.and_eq_true, decide_eq_true_eq] at hw hY hK
  obtain ⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩ := hw
  obtain ⟨⟨⟨⟨y1, y2⟩, y3⟩, y4⟩, y5⟩ := hY
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hK
  have w1 := zeq_ev w1
  have w2 := zeq_ev w2
  have w3 := zeq_ev w3
  have w4 := zeq_ev w4
  have w5 := zeq_ev w5
  have w6 := zeq_ev w6
  have y1 := ev_pos y1
  have y2 := ev_nn y2
  have y3 := zeq_ev y3
  have y4 := zeq_ev y4
  have y5 := zeq_ev y5
  simp only [ev_add, ev_mul, ev_neg, ev_row, ev_int, ev_1, ev_rr, h11, hqq, h1q, ev_pev, ev_zero] at w1 w2 w3 w4 w5 w6 y1 y2 y3 y4 y5
  push_cast at w1 w2 w3 w4 w5 w6 y1 y2 y3 y4 y5
  have b1 : P (pmul [(1, 0), (-1, 0)] [(1, 0), (-1, 0)]) = (1 - X) * (1 - X) := by
    simp only [P_mul, P, ev_int]; push_cast; simp only [map_neg, map_one, map_zero]; ring
  have b2 : P (pmul [(1, 0), (-1, 0)] [(1, 0), (-2, 1)]) = (1 - X) * (1 - C (1 / rr) * X) := by
    simp only [P_mul, P, ev_int, ev_ri]; push_cast; simp only [map_neg, map_one, map_zero]; ring
  have b3 : P (pmul [(1, 0), (-2, 1)] [(1, 0), (-2, 1)]) = (1 - C (1 / rr) * X) * (1 - C (1 / rr) * X) := by
    simp only [P_mul, P, ev_int, ev_ri]; push_cast; simp only [map_neg, map_one, map_zero]; ring
  have cr : C (1 / rr) * (C (1 / 4) * X) = (C (1 / (4 * rr)) * X : ℝ[X]) := by
    rw [← mul_assoc, ← C_mul]; congr 2; field_simp
  have hk1 : P R.k1 = ∑ m ∈ Finset.range R.M, C (kf R.c1 m) * ((1 - C (1 / 4) * X) * (1 - C (1 / 4) * X)) ^ m := by
    rw [pow_of k1 k4, b1]; simp only [mul_comp, sub_comp, one_comp, X_comp]; rfl
  have hkm : P R.km = ∑ m ∈ Finset.range R.M, C (kf R.cm m) * ((1 - C (1 / 4) * X) * (1 - C (1 / (4 * rr)) * X)) ^ m := by
    rw [pow_of k2 k6, b2]; simp only [mul_comp, sub_comp, one_comp, X_comp, C_comp, cr]; rfl
  have hkq : P R.kq = ∑ m ∈ Finset.range R.M, C (kf R.cq m) * ((1 - C (1 / (4 * rr)) * X) * (1 - C (1 / (4 * rr)) * X)) ^ m := by
    rw [pow_of k3 k5, b3]; simp only [mul_comp, sub_comp, one_comp, X_comp, C_comp, cr]; rfl
  have posK : ∀ m x y, 0 ≤ kf R.c1 m * x ^ 2 + 2 * kf R.cm m * (x * y) + kf R.cq m * y ^ 2 := fun m x y => psdL_spec _ _ _ v.P m x y
  exact
  { hL := by have := of_decide_eq_true v.L0; exact_mod_cast this
    pA := P R.hA, pB := P R.hB, pC := P R.hC, pD := P R.hD, p1 := P R.g1, pq := P R.gq, pS := P R.gS, pδ := P R.dl
    k1 := P R.k1, km := P R.km, kq := P R.kq, c := cc, b1 := ev R.b1, bq := ev R.bq, M := R.M, κ1 := kf R.c1, κm := kf R.cm, κq := kf R.cq
    idA := fun Q _ _ z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ h1 h2 h3 h4 hz hw =>
      three_of one_pos ev_1 (by rw [ev_int]; norm_num) ev_E1 v.A (by rw [h1, map_one]) (by rw [h2, map_one]) (by rw [h3, map_one]) h4 hz hw
    idB := fun Q _ _ z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ h1 h2 h3 h4 hz hw =>
      three_of rr_pos ev_rr ev_2r ev_E2 v.B h1 h2 h3 (by rw [h4, map_one]) hz hw
    id1 := fun Q _ _ z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ h1 h2 h3 h4 hz hw => by
      have := id_equal one_pos (by rw [ev_int]; norm_num) v.o1 (by rw [h1, map_one]) (by rw [h2, map_one]) (by rw [h3, map_one]) (by rw [h4, map_one]) hz hw
      simpa only [div_one, map_one, one_pow] using this
    idq := fun Q _ _ z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ h1 h2 h3 h4 hz hw => id_equal rr_pos ev_2r v.oq h1 h2 h3 h4 hz hw
    idm := fun Q _ _ z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ h1 h2 h3 h4 hz hw => id_mix v h1 h2 h3 h4 hz hw
    hk1 := hk1, hkm := hkm, hkq := hkq, posK := posK
    posM := fun τ x y z h0 hx hy hz => by
      have := v.pos τ x y z h0 hx hy hz (fun x y => by
        have e1 : pv R.k1 τ = ∑ m ∈ Finset.range R.M, kf R.c1 m * ((1 - 1 / 4 * τ) * (1 - 1 / 4 * τ)) ^ m := by
          rw [pv, hk1]; simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one]
        have e2 : pv R.km τ = ∑ m ∈ Finset.range R.M, kf R.cm m * ((1 - 1 / 4 * τ) * (1 - 1 / (4 * rr) * τ)) ^ m := by
          rw [pv, hkm]; simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one]
        have e3 : pv R.kq τ = ∑ m ∈ Finset.range R.M, kf R.cq m * ((1 - 1 / (4 * rr) * τ) * (1 - 1 / (4 * rr) * τ)) ^ m := by
          rw [pv, hkq]; simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one]
        simp only [KM, Mat.form, pv_nil, e1, e2, e3]
        have : 0 ≤ ∑ m ∈ Finset.range R.M, (kf R.c1 m * ((1 - 1 / 4 * τ) ^ m * x) ^ 2 + 2 * kf R.cm m * (((1 - 1 / 4 * τ) ^ m * x) * ((1 - 1 / (4 * rr) * τ) ^ m * y)) + kf R.cq m * ((1 - 1 / (4 * rr) * τ) ^ m * y) ^ 2) :=
          Finset.sum_nonneg fun m _ => posK m _ _
        refine this.trans_eq ?_
        have e4 := sum3 R.M (fun m => kf R.c1 m * ((1 - 1 / 4 * τ) * (1 - 1 / 4 * τ)) ^ m) (fun m => kf R.cq m * ((1 - 1 / (4 * rr) * τ) * (1 - 1 / (4 * rr) * τ)) ^ m)
          (fun m => kf R.cm m * ((1 - 1 / 4 * τ) * (1 - 1 / (4 * rr) * τ)) ^ m) x y
        have e6 : ∀ m ∈ Finset.range R.M, (kf R.c1 m * ((1 - 1 / 4 * τ) ^ m * x) ^ 2 + 2 * kf R.cm m * (((1 - 1 / 4 * τ) ^ m * x) * ((1 - 1 / (4 * rr) * τ) ^ m * y)) + kf R.cq m * ((1 - 1 / (4 * rr) * τ) ^ m * y) ^ 2)
          = kf R.c1 m * ((1 - 1 / 4 * τ) * (1 - 1 / 4 * τ)) ^ m * x ^ 2 + kf R.cq m * ((1 - 1 / (4 * rr) * τ) * (1 - 1 / (4 * rr) * τ)) ^ m * y ^ 2 + 2 * (kf R.cm m * ((1 - 1 / 4 * τ) * (1 - 1 / (4 * rr) * τ)) ^ m) * (x * y) := fun m _ => by
          generalize 1 - 1 / 4 * τ = u
          generalize 1 - 1 / (4 * rr) * τ = v
          rw [mul_pow u u, mul_pow v v, mul_pow u v]; ring
        rw [Finset.sum_congr rfl e6, ← e4]; ring)
      simp only [GM, KM, Mat.form, pv_nil, ← cc_eval] at this
      simp only [eval_sub, eval_mul, eval_pow]
      simp only [pv] at this
      linarith
    posδ := v.posδ
    c0 := cc0, c1 := cc1, cr := ccr
    w1 := by linarith, wq := by linarith, w3 := by linarith, w4 := by linarith, g1 := by linarith, gq := by linarith
    posY := fun x y => by
      simp only [eval_sub]
      have hh := psd2x2 y1.le (b := (P R.gq).eval 0 - (P R.kq).eval 0) (c := (P R.hC).eval 0 - (P R.km).eval 0) (by
        have : 0 ≤ ((P R.g1).eval 0 + -(P R.k1).eval 0) * ((P R.gq).eval 0 - (P R.kq).eval 0) := by nlinarith [mul_self_nonneg ((P R.hC).eval 0 + -(P R.km).eval 0)]
        exact nonneg_of_mul_nonneg_right this y1) (by linarith) (x - 12) (y - 12)
      linear_combination hh - y3 - (2 * x - 12) * y4 - (2 * y - 12) * y5 }

end Raw
end Dodecagonal
