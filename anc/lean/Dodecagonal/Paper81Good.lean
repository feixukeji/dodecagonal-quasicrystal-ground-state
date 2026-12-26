import Dodecagonal.Paper81Mix
import Dodecagonal.Paper81Raw
import Dodecagonal.Cont

/-! # The data of the two certificates satisfy the conditions -/

namespace Dodecagonal
open Polynomial Matrix Cir ZP

namespace P81
open Data

/-- the data of the paper from the integer data -/
noncomputable def ofRaw (R : Raw) (bt gm : Z3) : Data where
  hA := C (1 / (R.L : ℝ)) * P R.hA
  hB := C (1 / (R.L : ℝ)) * P R.hB
  hC := C (1 / (R.L : ℝ)) * P R.hC
  hD := C (1 / (R.L : ℝ)) * P R.hD
  N := 24
  c11 n := gf R.c1 n / R.L
  cqq n := gf R.cq n / R.L
  c1q n := gf R.cm n / R.L
  β := ev bt / R.L
  γ := ev gm / R.L
  b₁ := ev R.b1 / R.L
  b_q := ev R.bq / R.L

section
variable {R : Raw} {bt gm : Z3}

/-- the expansion in a Chebyshev basis -/
lemma cheb24 {g c : List Z3} {h : Z3} {r : ℝ} (hr : 0 < r) (eh : ev h = 2 * r) (hk : peq (pcomp h h g) (chb c) = true) (hl : c.length ≤ 24) (L : ℝ) :
    ∑ n ∈ Finset.range 24, C (gf c n / L) * (Chebyshev.T ℝ n).comp (C (1 / (2 * r)) * (X - C (2 * r))) = C (1 / L) * P g := by
  have k := P_eq hk
  rw [P_comp, eh, chb_spec, fsum_range _ _ hl] at k
  have k2 := congrArg (fun p => p.comp (C (1 / (2 * r)) * (X - C (2 * r)))) k
  simp only [comp_assoc, Polynomial.sum_comp, add_comp, mul_comp, C_comp, X_comp] at k2
  have h5 : (C (2 * r) * C (1 / (2 * r)) : ℝ[X]) = 1 := by rw [← C_mul, mul_one_div_cancel (by positivity), C_1]
  have : (C (2 * r) + C (2 * r) * (C (1 / (2 * r)) * (X - C (2 * r))) : ℝ[X]) = X := by
    linear_combination (X - C (2 * r)) * h5
  rw [this, comp_X] at k2
  rw [k2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [← mul_assoc, ← C_mul]; congr 2; ring

lemma gf_ods : ∀ (l : List Z3) (m : ℕ), gf (ods l) m = gf l (2 * m + 1)
  | [], m => by simp [ods, gf_nil]
  | [a], m => by rw [ods, gf_nil, gf_succ, gf_nil]
  | a :: b :: l, 0 => rfl
  | a :: b :: l, m + 1 => by rw [ods, gf_succ, gf_ods l m, show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, gf_succ, gf_succ]
lemma evs_len : ∀ l : List Z3, (evs l).length = (l.length + 1) / 2
  | [] => rfl
  | [a] => by simp [evs]
  | a :: b :: l => by simp only [evs, List.length_cons, evs_len l]; omega
lemma ods_len : ∀ l : List Z3, (ods l).length = l.length / 2
  | [] => rfl
  | [a] => by simp [ods]
  | a :: b :: l => by simp only [ods, List.length_cons, ods_len l]; omega
lemma T_step (n : ℤ) : Chebyshev.T ℝ (n + 4) = (4 * X ^ 2 - 2) * Chebyshev.T ℝ (n + 2) - Chebyshev.T ℝ n := by
  have h := Chebyshev.T_mul_T ℝ 2 (n + 2)
  rw [Chebyshev.T_two, show (2 : ℤ) + (n + 2) = n + 4 by ring, show (2 : ℤ) - (n + 2) = -n by ring, Chebyshev.T_neg] at h
  linear_combination -h
/-- even part of the basis -/
noncomputable def Fe (n : ℕ) : ℝ[X] := (Chebyshev.T ℝ ((2 * n : ℕ) : ℤ)).comp (C (1 / q) * X)
/-- odd part of the basis -/
noncomputable def Fo (n : ℕ) : ℝ[X] := C (2 * q) * (Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).comp (C (1 / q) * X)
lemma Pstep : P [(-2, 0), (0, 0), (8, -4)] = 4 * (C (1 / q) * X) ^ 2 - 2 := by
  have h : ev (8, -4) = 4 * (1 / q) ^ 2 := by
    rw [one_div, inv_pow, q2r, ← one_div, Raw.r_inv]; simp only [ev]; push_cast; ring
  simp only [P, h, ev_int]; push_cast
  simp only [map_neg, map_zero, map_ofNat, map_mul, map_pow]; ring
lemma Fe_step (n : ℕ) : Fe (n + 2) = P [(-2, 0), (0, 0), (8, -4)] * Fe (n + 1) + P [(-1, 0)] * Fe n := by
  have h := congrArg (fun p => p.comp (C (1 / q) * X)) (T_step ((2 * n : ℕ) : ℤ))
  simp only [mul_comp, sub_comp, pow_comp, X_comp, ofNat_comp] at h
  rw [Pstep, Raw.P_one, ev_int, Fe, Fe, Fe, show ((2 * (n + 2) : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) + 4 by push_cast; ring, show ((2 * (n + 1) : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) + 2 by push_cast; ring, h]
  push_cast; simp only [map_neg, map_one]; ring
lemma Fo_step (n : ℕ) : Fo (n + 2) = P [(-2, 0), (0, 0), (8, -4)] * Fo (n + 1) + P [(-1, 0)] * Fo n := by
  have h := congrArg (fun p => p.comp (C (1 / q) * X)) (T_step ((2 * n + 1 : ℕ) : ℤ))
  simp only [mul_comp, sub_comp, pow_comp, X_comp, ofNat_comp] at h
  rw [Pstep, Raw.P_one, ev_int, Fo, Fo, Fo, show ((2 * (n + 2) + 1 : ℕ) : ℤ) = ((2 * n + 1 : ℕ) : ℤ) + 4 by push_cast; ring, show ((2 * (n + 1) + 1 : ℕ) : ℤ) = ((2 * n + 1 : ℕ) : ℤ) + 2 by push_cast; ring, h]
  push_cast; simp only [map_neg, map_one]; ring
lemma qi : C q * C (1 / q) = (1 : ℝ[X]) := by rw [← C_mul, mul_one_div_cancel q_pos.ne', C_1]
lemma Fe0 : P [(1, 0)] = Fe 0 := by simp [Fe, P, ev_int]
lemma Fe1 : P [(-1, 0), (0, 0), (4, -2)] = Fe 1 := by
  have h : ev (4, -2) = 2 * (1 / q) ^ 2 := by
    rw [one_div, inv_pow, q2r, ← one_div, Raw.r_inv]; simp only [ev]; push_cast; ring
  rw [Fe, show ((2 * 1 : ℕ) : ℤ) = 2 by norm_num, Chebyshev.T_two]
  simp only [P, h, ev_int, mul_comp, sub_comp, pow_comp, X_comp, ofNat_comp, one_comp]; push_cast
  simp only [map_neg, map_zero, map_one, map_ofNat, map_mul, map_pow]; ring
lemma Fo0 : P [(0, 0), (2, 0)] = Fo 0 := by
  rw [Fo, show ((2 * 0 + 1 : ℕ) : ℤ) = 1 by norm_num, Chebyshev.T_one]
  simp only [P, ev_int, X_comp]; push_cast
  simp only [map_zero, map_ofNat, map_mul]; linear_combination (-2 * X) * qi
lemma Fo1 : P [(0, 0), (-6, 0), (0, 0), (16, -8)] = Fo 1 := by
  have h : ev (16, -8) = 8 * (1 / q) ^ 2 := by
    rw [one_div, inv_pow, q2r, ← one_div, Raw.r_inv]; simp only [ev]; push_cast; ring
  rw [Fo, show ((2 * 1 + 1 : ℕ) : ℤ) = 1 + 2 by norm_num, Chebyshev.T_add_two, show (1 + 1 : ℤ) = 2 by norm_num, Chebyshev.T_two, Chebyshev.T_one]
  simp only [P, h, ev_int, mul_comp, sub_comp, pow_comp, X_comp, ofNat_comp, one_comp]; push_cast
  simp only [map_neg, map_zero, map_ofNat, map_mul, map_pow]
  linear_combination (6 * X - 8 * X ^ 3 * C (1 / q) ^ 2) * qi
lemma two_sum {A : List Z3} {F : ℕ → ℝ[X]} (hF : ∀ n, F (n + 2) = P A * F (n + 1) + P [(-1, 0)] * F n) {p q l : List Z3} (h0 : P p = F 0) (h1 : P q = F 1) {N : ℕ} (hl : l.length ≤ N) :
    P (two A [(-1, 0)] l p q) = ∑ n ∈ Finset.range N, C (gf l n) * F n := by
  rw [two_spec hF l p q 0 h0 h1, fsum_range _ _ hl]
  exact Finset.sum_congr rfl fun n _ => by rw [zero_add]

variable (v : R.Valid) (v2 : R.Valid2 bt gm)
include v v2

lemma g11_eq : (ofRaw R bt gm).g11 = C (1 / (R.L : ℝ)) * P R.g1 := by
  have h1 := v.o1
  have h2 := v2.len
  simp only [Raw.ck1, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  have := cheb24 one_pos (by rw [ev_int]; norm_num) h1.1.1 h2.1.1 (R.L : ℝ)
  simp only [mul_one] at this
  exact this
lemma gqq_eq : (ofRaw R bt gm).gqq = C (1 / (R.L : ℝ)) * P R.gq := by
  have h1 := v.oq
  have h2 := v2.len
  simp only [Raw.ckq, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  have := cheb24 rr_pos Raw.ev_2r h1.1.1 h2.1.2 (R.L : ℝ)
  simp only [Data.gqq, q2r]; exact this
lemma g1q_eq : (ofRaw R bt gm).g1q = C (1 / (R.L : ℝ)) * (2 * P R.gS - P R.hD) := by
  have h2 := v2.len
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have k := P_eq v2.cm
  rw [P_comp, P_add, two_sum Fe_step Fe0 Fe1 (N := 12) (by rw [evs_len]; omega), two_sum Fo_step Fo0 Fo1 (N := 12) (by rw [ods_len]; omega), ← Finset.sum_add_distrib] at k
  have k2 := congrArg (fun p => p.comp (C (1 / 2) * (X - C (1 + q ^ 2)))) k
  have c2 : (C (2 : ℝ) * C (1 / 2) : ℝ[X]) = 1 := by rw [← C_mul]; norm_num
  have e1 : (C (ev (3, 1)) + C (ev (2, 0)) * X : ℝ[X]).comp (C (1 / 2) * (X - C (1 + q ^ 2))) = X := by
    rw [Raw.ev_1r, ev_int, ← q2r]; push_cast
    simp only [add_comp, mul_comp, C_comp, X_comp]; linear_combination (X - C (1 + q ^ 2)) * c2
  rw [comp_assoc, e1, comp_X, Raw.G1q, P_add, P_smul, P_smul, ev_int, ev_int] at k2
  have e2 : (C (1 / q) * X : ℝ[X]).comp (C (1 / 2) * (X - C (1 + q ^ 2))) = C (1 / (2 * q)) * (X - C (1 + q ^ 2)) := by
    simp only [mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul]; congr 2; have := q_pos.ne'; field_simp
  have e3 : 2 * P R.gS - P R.hD = ∑ m ∈ Finset.range 12, (C (gf R.cm (2 * m)) * (C (if Even (2 * m) then 1 else 2 * q) * (Chebyshev.T ℝ (2 * m : ℕ)).comp (C (1 / (2 * q)) * (X - C (1 + q ^ 2))))
      + C (gf R.cm (2 * m + 1)) * (C (if Even (2 * m + 1) then 1 else 2 * q) * (Chebyshev.T ℝ (2 * m + 1 : ℕ)).comp (C (1 / (2 * q)) * (X - C (1 + q ^ 2))))) := by
    have : 2 * P R.gS - P R.hD = C (((2 : ℤ) : ℝ)) * P R.gS + C (((-1 : ℤ) : ℝ)) * P R.hD := by push_cast; simp only [map_neg, map_one, map_ofNat]; ring
    rw [this, k2]
    simp only [Polynomial.sum_comp, add_comp, mul_comp, C_comp]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fe, Fo, mul_comp, C_comp, comp_assoc, comp_assoc, e2, gf_evs, gf_ods, if_pos (even_two_mul m), if_neg (by simp), C_1, one_mul]
  rw [e3, ← sum_even_odd (fun n => C (gf R.cm n) * (C (if Even n then 1 else 2 * q) * (Chebyshev.T ℝ n).comp (C (1 / (2 * q)) * (X - C (1 + q ^ 2))))) 12, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_assoc (C (1 / (R.L : ℝ))), ← C_mul]
  congr 2
  change gf R.cm n / R.L = _; ring
lemma dl_eq : (ofRaw R bt gm).g1q - (ofRaw R bt gm).hD = C 2 * w * (C (1 / (R.L : ℝ)) * P R.dl) := by
  rw [g1q_eq v v2]
  change _ - C (1 / (R.L : ℝ)) * P R.hD = _
  rw [Raw.hS_eq v.S, w, q2r, show (C 2 : ℝ[X]) = 2 from map_ofNat C 2]; ring
lemma G_form (τ : ℝ) (y : Fin 3 → ℝ) : y ⬝ᵥ ((ofRaw R bt gm).G τ *ᵥ y) = 1 / R.L * R.GM.form τ (y 0) (y 1) (y 2) := by
  have e1 := g11_eq v v2
  have e2 := gqq_eq v v2
  have e3 := g1q_eq v v2
  have a1 : (ofRaw R bt gm).hA = C (1 / (R.L : ℝ)) * P R.hA := rfl
  have a2 : (ofRaw R bt gm).hB = C (1 / (R.L : ℝ)) * P R.hB := rfl
  have a3 : (ofRaw R bt gm).hC = C (1 / (R.L : ℝ)) * P R.hC := rfl
  have a4 : (ofRaw R bt gm).hD = C (1 / (R.L : ℝ)) * P R.hD := rfl
  rw [Data.G, e1, e2, e3, a1, a2, a3, a4]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Mat.form, Raw.GM, pv]; ring
omit v v2 in
/-- sums over the even `n` -/
lemma evn_sum (f : ℕ → ℝ) : ∑ n ∈ (ofRaw R bt gm).evn, f n = ∑ m ∈ Finset.range 12, if m = 0 then 0 else f (2 * m) := by
  have : (ofRaw R bt gm).evn = (Finset.range 24).filter fun n => 2 ≤ n ∧ Even n := rfl
  rw [this, Finset.sum_filter]
  simp [Finset.sum_range_succ, Nat.even_iff]
omit v v2 in
lemma kap_len (l : List Z3) : (Raw.kap l).length = (evs l).length := by
  have h : (psmul (-2, 0) (evs l)).length = (evs l).length := psmul_length _ _
  rw [← h, Raw.kap]
  rcases psmul (-2, 0) (evs l) with _ | ⟨a, t⟩ <;> rfl
omit v v2 in
lemma kf_sum {c : List Z3} (h : c.length ≤ 24) {M : ℕ} (hM : (Raw.kap c).length ≤ M) (u : ℝ) :
    ∑ m ∈ Finset.range M, Raw.kf c m * u ^ m = ∑ m ∈ Finset.range 12, if m = 0 then 0 else -2 * gf c (2 * m) * u ^ m := by
  have h1 := (fsum_range (fun m => (C u) ^ m) (Raw.kap c) hM).symm.trans (fsum_range (fun m => (C u) ^ m) (Raw.kap c) (N := 12) (by rw [kap_len, evs_len]; omega))
  have h2 := congrArg (Polynomial.eval 0) h1
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_C] at h2
  refine h2.trans (Finset.sum_congr rfl fun m _ => ?_)
  split_ifs with h0
  · subst h0; have := Raw.kf_zero c; rw [Raw.kf] at this; rw [this, zero_mul]
  · rw [← Raw.kf_eq c m h0]; rfl
lemma K_eq (τ : ℝ) : (ofRaw R bt gm).K τ 0 0 = 1 / R.L * pv R.k1 τ ∧ (ofRaw R bt gm).K τ 0 1 = 1 / R.L * pv R.km τ ∧ (ofRaw R bt gm).K τ 1 0 = 1 / R.L * pv R.km τ
    ∧ (ofRaw R bt gm).K τ 1 1 = 1 / R.L * pv R.kq τ := by
  have k1 := (Raw.mkCert v).hk1
  have k2 := (Raw.mkCert v).hkm
  have k3 := (Raw.mkCert v).hkq
  change P R.k1 = ∑ m ∈ Finset.range R.M, C (Raw.kf R.c1 m) * _ at k1
  change P R.km = ∑ m ∈ Finset.range R.M, C (Raw.kf R.cm m) * _ at k2
  change P R.kq = ∑ m ∈ Finset.range R.M, C (Raw.kf R.cq m) * _ at k3
  have h2 := v2.len
  have hK := v.K
  simp only [Raw.ckK, Bool.and_eq_true, decide_eq_true_eq] at h2 hK
  have e1 : pv R.k1 τ = ∑ m ∈ Finset.range R.M, Raw.kf R.c1 m * ((1 - 1 / 4 * τ) * (1 - 1 / 4 * τ)) ^ m := by
    rw [pv, k1]; simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one]
  have e2 : pv R.km τ = ∑ m ∈ Finset.range R.M, Raw.kf R.cm m * ((1 - 1 / 4 * τ) * (1 - 1 / (4 * rr) * τ)) ^ m := by
    rw [pv, k2]; simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one]
  have e3 : pv R.kq τ = ∑ m ∈ Finset.range R.M, Raw.kf R.cq m * ((1 - 1 / (4 * rr) * τ) * (1 - 1 / (4 * rr) * τ)) ^ m := by
    rw [pv, k3]; simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one]
  rw [e1, e2, e3, kf_sum h2.1.1 hK.1.1.2, kf_sum h2.1.2 hK.1.2, kf_sum h2.2 hK.2]
  have r1 : rad 0 = 1 := rfl
  have r2 : rad 1 = q := rfl
  simp only [Data.K, of_apply, evn_sum, r1, r2, q2r, Finset.mul_sum, one_pow, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Finset.sum_congr rfl fun m _ => ?_
  all_goals
    split_ifs with h0
    · simp
    · have a1 : 1 / 4 * τ = τ / 4 := by ring
      have a2 : 1 / (4 * rr) * τ = τ / (4 * rr) := by ring
      simp only [Nat.mul_div_cancel_left m two_pos, a1, a2, mul_pow]
      simp [Data.Kn, ofRaw, Data.rad, q2r]; try ring
omit v v2 in
/-- the alternating sum -/
lemma alt_sum {c : List Z3} (h : c.length ≤ 24) {T : ℤ} (hT : zeq (alt c) (T, 0) = true) (L : ℝ) : ∑ n ∈ Finset.range 24, gf c n / L * (1 + 2 * (-1) ^ n) = T / L := by
  have e := zeq_ev hT
  rw [ev_int, alt_spec c 12 h] at e
  rw [← e, Finset.sum_div, Finset.sum_range_succ_comm]
  simp [Finset.sum_range_succ]; ring
omit v v2 in
/-- a quadratic form with positive leading minors -/
lemma pd_form {a b c d e f : ℝ} (h1 : 0 < a) (h2 : 0 < a * b - d ^ 2) (h3 : 0 < (a * b - d ^ 2) * c - (a * f ^ 2 + b * e ^ 2 - 2 * (d * (e * f)))) {x y z : ℝ} (h : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * (x * y) + 2 * e * (x * z) + 2 * f * (y * z) := by
  set m := a * b - d ^ 2
  have key : (a * m) * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * (x * y) + 2 * e * (x * z) + 2 * f * (y * z))
      = m * (a * x + d * y + e * z) ^ 2 + (m * y + (a * f - d * e) * z) ^ 2 + a * (m * c - (a * f ^ 2 + b * e ^ 2 - 2 * (d * (e * f)))) * z ^ 2 := by
    simp only [m]; ring
  have hp : 0 < (a * m) * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * (x * y) + 2 * e * (x * z) + 2 * f * (y * z)) := by
    rw [key]
    have p1 := mul_nonneg h2.le (sq_nonneg (a * x + d * y + e * z))
    have p2 := sq_nonneg (m * y + (a * f - d * e) * z)
    by_cases hz : z = 0
    · subst hz
      by_cases hy : y = 0
      · subst hy
        have hx : x ≠ 0 := fun hx => h ⟨hx, rfl, rfl⟩
        have : 0 < (a * x) ^ 2 := by positivity
        simp only [mul_zero, add_zero] at p1 p2 ⊢; nlinarith [mul_pos h2 this]
      · have : 0 < (m * y) ^ 2 := by positivity
        simp only [mul_zero, add_zero] at p1 p2 ⊢; linarith
    · have := mul_pos (mul_pos h1 h3) (show 0 < z ^ 2 by positivity)
      linarith
  exact pos_of_mul_pos_right hp (mul_pos h1 h2).le
omit v v2 in
lemma pd_raw {z₀ : Z3} (h : R.ckpd z₀ = true) {x y z : ℝ} (h' : ¬(x = 0 ∧ y = 0 ∧ z = 0)) : 0 < R.GM.form (ev z₀) x y z := by
  simp only [Raw.ckpd, Bool.and_eq_true] at h
  have h1 := ev_pos h.1.1
  have h2 := ev_pos h.1.2
  have h3 := ev_pos h.2
  simp only [Raw.m3, Raw.m2, ev_add, ev_mul, ev_neg, ev_pev, ev_int] at h1 h2 h3
  push_cast at h3
  exact pd_form (b := (P R.gq).eval (ev z₀)) (c := (P R.gS).eval (ev z₀)) (d := (P R.hC).eval (ev z₀)) (e := (P R.hA).eval (ev z₀)) (f := (P R.hB).eval (ev z₀)) h1 (by linarith) (by linarith) h'
omit v v2 in
/-- homogenization -/
lemma homog {c b1 b2 a11 a12 a22 : ℝ} (h : ∀ x y : ℝ, 0 ≤ c + 2 * b1 * x + 2 * b2 * y + (a11 * x ^ 2 + a22 * y ^ 2 + 2 * a12 * (x * y))) (s x y : ℝ) :
    0 ≤ c * s ^ 2 + 2 * b1 * (s * x) + 2 * b2 * (s * y) + (a11 * x ^ 2 + a22 * y ^ 2 + 2 * a12 * (x * y)) := by
  by_cases hs : s = 0
  · subst hs
    by_contra hc
    push Not at hc
    set A := -(a11 * x ^ 2 + a22 * y ^ 2 + 2 * a12 * (x * y)) with hA
    have hA0 : 0 < A := by simp only [hA]; nlinarith
    set B := 2 * b1 * x + 2 * b2 * y with hB
    set l := (|B| + |c| + 1) / A + 1 with hl
    have hl1 : 1 ≤ l := by have : 0 ≤ (|B| + |c| + 1) / A := by positivity
                           linarith
    have hl2 : |B| + |c| + 1 ≤ l * A := by rw [hl, add_mul, div_mul_cancel₀ _ hA0.ne']; linarith
    have h1 := h (l * x) (l * y)
    have h2 : c + l * B - l ^ 2 * A = c + 2 * b1 * (l * x) + 2 * b2 * (l * y) + (a11 * (l * x) ^ 2 + a22 * (l * y) ^ 2 + 2 * a12 * (l * x * (l * y))) := by
      simp only [hA, hB]; ring
    rw [← h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hl2 (by linarith : 0 ≤ l)
    have h4 := mul_le_mul_of_nonneg_left (le_abs_self B) (by linarith : 0 ≤ l)
    have h5 := mul_le_mul_of_nonneg_right hl1 (abs_nonneg c)
    have h6 := le_abs_self c
    nlinarith
  · have h1 := mul_nonneg (sq_nonneg s) (h (x / s) (y / s))
    refine h1.trans_eq ?_
    field_simp

omit v v2 in
lemma aev (x : ℝ) (F : ℝ[X]) : aeval (x : ℂ) F = ((F.eval x : ℝ) : ℂ) := by
  rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
omit v v2 in
lemma nrm (k : ℂ) : k * (starRingEnd ℂ) k = ((‖k‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
omit v2 in
lemma hC_of (τ a b : ℂ) (ha : a ^ 2 = 1 - τ / 4) (hb : b ^ 2 = (q : ℂ) ^ 2 - τ / 4) : aeval τ (P R.hC) = R.T - aeval ((a + b) ^ 2) (P R.hD) - aeval ((b - a) ^ 2) (P R.hD) := by
  have hq : (q : ℂ) ^ 2 = rr := by exact_mod_cast q2r
  rw [hq] at hb
  have e := Ls_eq ((a + b) ^ 2 - (1 + rr)) ((b - a) ^ 2 - (1 + rr)) (P R.Du)
  rw [Raw.hC_eq v.C, map_sub, aeval_mirror]
  have e1 : (a + b) ^ 2 - (1 + rr) + ((b - a) ^ 2 - (1 + rr)) = -τ := by linear_combination 2 * ha + 2 * hb
  have e2 : ((a + b) ^ 2 - (1 + rr)) * ((b - a) ^ 2 - (1 + rr)) = τ * algebraMap ℝ ℂ (1 + rr) - algebraMap ℝ ℂ (4 * rr) := by
    simp only [Complex.coe_algebraMap]; push_cast
    linear_combination (b ^ 2 - a ^ 2 + rr - 1) * hb - (b ^ 2 - a ^ 2 + rr - 1) * ha - 2 * (1 + rr) * ha - 2 * (1 + rr) * hb
  rw [e1, e2] at e
  rw [e, Raw.P_D, aeval_comp, aeval_comp]
  simp only [map_add, aeval_X, aeval_C, Complex.coe_algebraMap, map_one]
  push_cast
  rw [sub_add_cancel, sub_add_cancel]; ring

theorem good {t : ℝ} (hT : (R.T : ℝ) = 3 * t * R.L) : (ofRaw R bt gm).Good t := by
  have hL : 0 < (R.L : ℝ) := (Raw.mkCert v).hL
  have hL' := hL.ne'
  have TL : (R.T : ℝ) / R.L = 3 * t := by rw [hT]; field_simp
  obtain ⟨q1, q2, q3, r1, r2⟩ := Raw.q_bds
  have a1 : (ofRaw R bt gm).hA = C (1 / (R.L : ℝ)) * P R.hA := rfl
  have a2 : (ofRaw R bt gm).hB = C (1 / (R.L : ℝ)) * P R.hB := rfl
  have a3 : (ofRaw R bt gm).hC = C (1 / (R.L : ℝ)) * P R.hC := rfl
  have a4 : (ofRaw R bt gm).hD = C (1 / (R.L : ℝ)) * P R.hD := rfl
  have hq1 : (q - 1) ^ 2 = rr - 2 * q + 1 := by rw [← q3]; ring
  have hq2 : (q + 1) ^ 2 = rr + 2 * q + 1 := by rw [← q3]; ring
  have hC : ∀ τ a b : ℂ, a ^ 2 = 1 - τ / 4 → b ^ 2 = (q : ℂ) ^ 2 - τ / 4 → aeval τ (ofRaw R bt gm).hC = 3 * t - aeval ((a + b) ^ 2) (ofRaw R bt gm).hD - aeval ((b - a) ^ 2) (ofRaw R bt gm).hD := by
    intro τ a b ha hb
    have TL' : ((R.L : ℝ) : ℂ)⁻¹ * R.T = 3 * t := by
      have := congrArg (fun x : ℝ => (x : ℂ)) TL; push_cast at this ⊢; rw [← this]; ring
    simp only [a3, a4, map_mul, hC_of v τ a b ha hb, aeval_C, Complex.coe_algebraMap, ← TL']
    push_cast; ring
  have I3 : (ofRaw R bt gm).g11.eval 4 + 2 * (ofRaw R bt gm).g11.eval 0 = 3 * t := by
    have h1 := v.o1
    have h2 := v2.len
    simp only [Raw.ck1, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rw [g11_0, g11_4, Finset.mul_sum, ← Finset.sum_add_distrib, ← TL, ← alt_sum h2.1.1 h1.1.2]
    exact Finset.sum_congr rfl fun n _ => by change gf R.c1 n / R.L + 2 * (gf R.c1 n / R.L * _) = _; ring
  have I3' : (ofRaw R bt gm).gqq.eval (4 * q ^ 2) + 2 * (ofRaw R bt gm).gqq.eval 0 = 3 * t := by
    have h1 := v.oq
    have h2 := v2.len
    simp only [Raw.ckq, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rw [gqq_0, gqq_4, Finset.mul_sum, ← Finset.sum_add_distrib, ← TL, ← alt_sum h2.1.2 h1.1.2]
    exact Finset.sum_congr rfl fun n _ => by change gf R.cq n / R.L + 2 * (gf R.cq n / R.L * _) = _; ring
  have L2 : ∀ x y : ℝ, 1 / (R.L : ℝ) * x = y / R.L ↔ x = y := fun x y => by
    rw [one_div, inv_mul_eq_div]; exact div_left_inj' hL'
  have Li : 0 < 1 / (R.L : ℝ) := by positivity
  have dl := dl_eq v v2
  have I4 : (ofRaw R bt gm).g1q.eval ((q + 1) ^ 2) = (ofRaw R bt gm).hD.eval ((q + 1) ^ 2) ∧ (ofRaw R bt gm).g1q.eval ((q - 1) ^ 2) = (ofRaw R bt gm).hD.eval ((q - 1) ^ 2) := by
    have h1 := congrArg (Polynomial.eval ((q + 1) ^ 2)) dl
    have h2 := congrArg (Polynomial.eval ((q - 1) ^ 2)) dl
    have w1 : w.eval ((q + 1) ^ 2) = 0 := by simp only [w, eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
    have w2 : w.eval ((q - 1) ^ 2) = 0 := by simp only [w, eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
    rw [eval_sub, eval_mul, eval_mul, w1, mul_zero, zero_mul] at h1
    rw [eval_sub, eval_mul, eval_mul, w2, mul_zero, zero_mul] at h2
    exact ⟨by linarith, by linarith⟩
  have N0 : 0 < (ofRaw R bt gm).N := by change 0 < 24; norm_num
  have H1 := H_11 N0 I3
  have H2 := H_qq N0 I3'
  have H3 := H_1q N0 hC I4
  have ev1 : ev (1, 0) = 1 := Raw.ev_1
  have evr : ev (2, 1) = q ^ 2 := by rw [q2r]; exact Raw.ev_rr
  have Gmv : ∀ τ, (ofRaw R bt gm).G τ *ᵥ v0 = ![1 / R.L * (2 * (P R.g1).eval τ + 2 * (P R.hC).eval τ + 4 * (P R.hA).eval τ), 1 / R.L * (2 * (P R.hC).eval τ + 2 * (P R.gq).eval τ + 4 * (P R.hB).eval τ),
      1 / R.L * (2 * (P R.hA).eval τ + 2 * (P R.hB).eval τ + 4 * (P R.gS).eval τ)] := fun τ => by
    rw [Data.G, g11_eq v v2, gqq_eq v v2, g1q_eq v v2, a1, a2, a3, a4]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v0] <;> ring
  have w1 : 2 * (2 * (P R.g1).eval 1 + 2 * (P R.hC).eval 1 + 4 * (P R.hA).eval 1) = R.L := (Raw.mkCert v).w1
  have wq : 2 * (2 * (P R.hC).eval rr + 2 * (P R.gq).eval rr + 4 * (P R.hB).eval rr) = R.L := (Raw.mkCert v).wq
  have w3 : 2 * (2 * (2 * (P R.hA).eval 1 + 2 * (P R.hB).eval 1 + 4 * (P R.gS).eval 1) + (2 * (P R.g1).eval rr + 2 * (P R.hC).eval rr + 4 * (P R.hA).eval rr)) = 3 * R.L := (Raw.mkCert v).w3
  have w4 : 2 * ((2 * (P R.hC).eval 1 + 2 * (P R.gq).eval 1 + 4 * (P R.hB).eval 1) + 2 * (2 * (P R.hA).eval rr + 2 * (P R.hB).eval rr + 4 * (P R.gS).eval rr)) = 3 * R.L := (Raw.mkCert v).w4
  have cg1 : 2 * (2 * (P R.g1).eval 1 + 2 * (P R.hC).eval 1 + 4 * (P R.hA).eval 1) + 2 * (2 * (P R.hC).eval 1 + 2 * (P R.gq).eval 1 + 4 * (P R.hB).eval 1)
    + 4 * (2 * (P R.hA).eval 1 + 2 * (P R.hB).eval 1 + 4 * (P R.gS).eval 1) + 2 * ev R.b1 = 12 * R.L - 94 * R.T := (Raw.mkCert v).g1
  have cgq : 2 * (2 * (P R.g1).eval rr + 2 * (P R.hC).eval rr + 4 * (P R.hA).eval rr) + 2 * (2 * (P R.hC).eval rr + 2 * (P R.gq).eval rr + 4 * (P R.hB).eval rr)
    + 4 * (2 * (P R.hA).eval rr + 2 * (P R.hB).eval rr + 4 * (P R.gS).eval rr) + 2 * ev R.bq = 12 * R.L - 94 * R.T := (Raw.mkCert v).gq
  have hbg := v2.bg
  simp only [Bool.and_eq_true] at hbg
  have hb := zeq_ev hbg.1
  have hg := zeq_ev hbg.2
  rw [Raw.ev_row, ev_neg, ev1] at hb
  rw [Raw.ev_row, ev_neg, Raw.ev_rr] at hg
  have bL : (ofRaw R bt gm).β = ev bt / R.L := rfl
  have gL : (ofRaw R bt gm).γ = ev gm / R.L := rfl
  exact
  { N_pos := N0, hC_def := hC, I3 := I3, I3' := I3'
    I1 := fun k₁ k₂ k₃ k₄ h1 h2 h3 h4 hz => by
      have h := (Raw.mkCert v).idA ℂ k₁ k₂ k₃ k₄ ((starRingEnd ℂ) k₁) ((starRingEnd ℂ) k₂) ((starRingEnd ℂ) k₃) ((starRingEnd ℂ) k₄) (by rw [nrm, h1]; simp) (by rw [nrm, h2]; simp) (by rw [nrm, h3]; simp)
        (by rw [nrm, h4, q3]; rfl) hz (by rw [← map_add, ← map_add, ← map_add, hz, map_zero])
      simp only [← map_add, nrm, aev, Complex.coe_algebraMap] at h
      have h' : (P R.hA).eval (‖k₁ + k₂‖ ^ 2) + (P R.hA).eval (‖k₁ + k₃‖ ^ 2) + (P R.hA).eval (‖k₂ + k₃‖ ^ 2) = R.T := by exact_mod_cast h
      simp only [a1, eval_mul, eval_C]; rw [← TL, ← h']; ring
    I2 := fun k₁ k₂ k₃ k₄ h1 h2 h3 h4 hz => by
      have h := (Raw.mkCert v).idB ℂ k₁ k₂ k₃ k₄ ((starRingEnd ℂ) k₁) ((starRingEnd ℂ) k₂) ((starRingEnd ℂ) k₃) ((starRingEnd ℂ) k₄) (by rw [nrm, h1, q3]; rfl) (by rw [nrm, h2, q3]; rfl) (by rw [nrm, h3, q3]; rfl)
        (by rw [nrm, h4]; simp) hz (by rw [← map_add, ← map_add, ← map_add, hz, map_zero])
      simp only [← map_add, nrm, aev, Complex.coe_algebraMap] at h
      have h' : (P R.hB).eval (‖k₁ + k₂‖ ^ 2) + (P R.hB).eval (‖k₁ + k₃‖ ^ 2) + (P R.hB).eval (‖k₂ + k₃‖ ^ 2) = R.T := by exact_mod_cast h
      simp only [a2, eval_mul, eval_C]; rw [← TL, ← h']; ring
    dl := ⟨_, dl, fun τ h1 h2 => by
      rw [eval_mul, eval_C]
      exact mul_nonneg Li.le (v2.posδ τ (by rw [hq1] at h1; linarith) (by rw [hq2] at h2; linarith))⟩
    P1 := fun τ h0 y h1 h2 h3 => by
      rw [G_form v v2]
      refine mul_nonneg Li.le (v2.pos τ _ _ _ h0 (fun h => by have := h1 h; linarith) (fun h => by have := h2 h; rw [q3] at this; linarith) fun h => ?_)
      have := h3 h
      rw [hq1, hq2] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    P2 := fun τ h0 h1 y => by
      have h2 := v2.p2 τ (y 0) (y 1) h0 h1 (Raw.KM_nonneg v τ _ _)
      have h3 := G_form v v2 τ ![y 0, y 1, 0]
      obtain ⟨k1, k2, k3, k4⟩ := K_eq v v2 τ
      have h4 : y ⬝ᵥ ((Matrix.of fun i j : Fin 2 => (ofRaw R bt gm).G τ i.castSucc j.castSucc - (ofRaw R bt gm).K τ i j) *ᵥ y) = 1 / R.L * (R.GM.form τ (y 0) (y 1) 0 - R.KM.form τ (y 0) (y 1) 0) := by
        rw [mul_sub]
        have h5 : R.GM.form τ (y 0) (y 1) 0 = R.GM.form τ ((![y 0, y 1, 0] : Fin 3 → ℝ) 0) ((![y 0, y 1, 0] : Fin 3 → ℝ) 1) ((![y 0, y 1, 0] : Fin 3 → ℝ) 2) := rfl
        rw [h5, ← h3]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, of_apply, k1, k2, k3, k4]
        simp [Mat.form, Raw.KM, pv_nil]; ring
      rw [h4]; exact mul_nonneg Li.le (by linarith)
    P3 := fun n hn y => by
      obtain ⟨m, hm⟩ := (Finset.mem_filter.1 hn).2.2
      have hm2 := (Finset.mem_filter.1 hn).2.1
      have h : 0 ≤ Raw.kf R.c1 m * y 0 ^ 2 + 2 * Raw.kf R.cm m * (y 0 * y 1) + Raw.kf R.cq m * y 1 ^ 2 := (Raw.mkCert v).posK m (y 0) (y 1)
      have m0 : m ≠ 0 := by omega
      rw [Raw.kf_eq _ _ m0, Raw.kf_eq _ _ m0, Raw.kf_eq _ _ m0, two_mul m, ← hm] at h
      have := mul_nonneg Li.le h
      refine this.trans_eq ?_
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Data.Kn, ofRaw]; ring
    P3' := fun y => by
      have pY : ∀ x y : ℝ, 0 ≤ (1128 * (R.T : ℝ) - 96 * R.L) + 2 * ev R.b1 * x + 2 * ev R.bq * y + ((P R.g1 - P R.k1).eval 0 * x ^ 2 + (P R.gq - P R.kq).eval 0 * y ^ 2 + 2 * (P R.hC - P R.km).eval 0 * (x * y)) :=
        (Raw.mkCert v).posY
      have h := mul_nonneg Li.le (homog pY (y 0) (y 1) (y 2))
      obtain ⟨k1, k2, k3, k4⟩ := K_eq v v2 0
      rw [k1, g11_eq v v2] at H1
      rw [k4, gqq_eq v v2] at H2
      rw [k2, a3] at H3
      simp only [eval_mul, eval_C, pv] at H1 H2 H3
      simp only [eval_sub] at h
      have hc : 1 / (R.L : ℝ) * (1128 * R.T - 96 * R.L) = 3384 * t - 96 := by rw [hT]; field_simp; ring
      refine h.trans_eq ?_
      have e : y ⬝ᵥ ((ofRaw R bt gm).Y t *ᵥ y) = (3384 * t - 96) * y 0 ^ 2 + 2 * (ev R.b1 / R.L) * (y 0 * y 1) + 2 * (ev R.bq / R.L) * (y 0 * y 2) + (3 * t - 2 * (ofRaw R bt gm).c11 0) * y 1 ^ 2
          + (3 * t - 2 * (ofRaw R bt gm).cqq 0) * y 2 ^ 2 + 2 * (3 * t - 2 * (ofRaw R bt gm).c1q 0) * (y 1 * y 2) := by
        have b1 : (ofRaw R bt gm).b₁ = ev R.b1 / R.L := rfl
        have b2 : (ofRaw R bt gm).b_q = ev R.bq / R.L := rfl
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Data.Y, Data.H, b1, b2]; ring
      rw [e, ← H1, ← H2, ← H3, ← hc]; ring
    pd1 := fun y hy => by
      rw [G_form v v2]
      have h := mul_pos Li (pd_raw v2.pd1 (x := y 0) (y := y 1) (z := y 2) fun h => hy (by ext i; fin_cases i; exacts [h.1, h.2.1, h.2.2]))
      rwa [ev1] at h
    pdq := fun y hy => by
      rw [G_form v v2, ← evr]
      exact mul_pos Li (pd_raw v2.pdq fun h => hy (by ext i; fin_cases i; exacts [h.1, h.2.1, h.2.2]))
    x1e := by
      rw [Gmv, Data.x1, bL, gL]
      ext i
      fin_cases i <;> simp <;> field_simp <;> linarith
    xqe := by
      rw [Gmv, Data.xq, bL, gL, q3]
      ext i
      fin_cases i <;> simp <;> field_simp <;> linarith
    g1e := by
      rw [Gmv]
      have b1 : (ofRaw R bt gm).g₀1 t = 12 - 282 * t - 2 * (ev R.b1 / R.L) := rfl
      rw [b1]
      simp [dotProduct, Fin.sum_univ_three, v0]
      field_simp
      rw [hT] at cg1; linarith
    gqe := by
      rw [Gmv, q3]
      have b1 : (ofRaw R bt gm).g₀q t = 12 - 282 * t - 2 * (ev R.bq / R.L) := rfl
      rw [b1]
      simp [dotProduct, Fin.sum_univ_three, v0]
      field_simp
      rw [hT] at cgq; linarith }
end

/-- the data for `t = 4/141` and for `t = 22/705` -/
noncomputable def D₁ : Data := ofRaw CData1.raw CData1.beta CData1.gamma
noncomputable def D₂ : Data := ofRaw CData2.raw CData2.beta CData2.gamma
lemma good₁ : D₁.Good (4 / 141) := good CData1.valid CData1.valid2 T1_eq
lemma good₂ : D₂.Good (22 / 705) := good CData2.valid CData2.valid2 T2_eq
/-- **the data for `t ∈ [4/141, 22/705]`**: the affine interpolation of the two certificates -/
noncomputable def Dt (t : ℝ) : Data := Data.mix (tht t) D₁ D₂
lemma good_t {t : ℝ} (h1 : 4 / 141 ≤ t) (h2 : t ≤ 22 / 705) : (Dt t).Good t := by
  obtain ⟨h3, h4⟩ := tht_bds h1 h2
  have := Good.mix (tht t) (D := D₁) (D' := D₂) rfl good₁ good₂ h3 (by linarith)
  have e : (1 - tht t) * (4 / 141) + tht t * (22 / 705) = t := by unfold tht; ring
  rwa [e] at this
/-- **the interpolated data satisfy (I1)-(I4), (P1)-(P4)** -/
theorem cond_t {t : ℝ} (h1 : 4 / 141 ≤ t) (h2 : t ≤ 22 / 705) : (Dt t).Cond t := (good_t h1 h2).cond
end P81
end Dodecagonal
