import Mathlib

/-! # Algebra on four vectors of given lengths with sum zero

`z i`, `w i` are the coordinates `k₁ + i k₂`, `k₁ - i k₂` of the vector number `i`.  All identities are proved in an arbitrary
commutative `ℝ`-algebra in which `z i * w i` are the squared lengths and `∑ z = 0`, `∑ w = 0`; this replaces the division lemma of Section 8. -/

namespace Dodecagonal
namespace Cir
open Polynomial

variable {Q : Type*} [CommRing Q]

/-! ### Powers -/

lemma pow_one_add (ε : Q) (m : ℕ) : ∃ x, (1 + ε) ^ m = 1 + ε * x := by
  induction m with
  | zero => exact ⟨0, by ring⟩
  | succ m ih => obtain ⟨x, hx⟩ := ih; exact ⟨1 + x + ε * x, by rw [pow_succ, hx]; ring⟩

lemma pow_kill {ε A : Q} (h : ε * A = ε) (m : ℕ) : ε * A ^ m = ε := by
  induction m with
  | zero => ring
  | succ m ih => rw [pow_succ, ← mul_assoc, ih, h]

lemma pow_eps {ε A : Q} (h : ε * A = ε) (m : ℕ) : (A + ε) ^ m = A ^ m + (1 + ε) ^ m - 1 := by
  induction m with
  | zero => ring
  | succ m ih =>
    obtain ⟨x, hx⟩ := pow_one_add ε m
    have h1 := pow_kill h m
    rw [pow_succ, ih, pow_succ, pow_succ, hx]
    linear_combination h1 + x * h

lemma pow_two_eps {ε ε' : Q} (h : ε * ε' = 0) (m : ℕ) : (1 + ε + ε') ^ m = (1 + ε) ^ m + (1 + ε') ^ m - 1 := by
  induction m with
  | zero => ring
  | succ m ih =>
    obtain ⟨x, hx⟩ := pow_one_add ε m
    obtain ⟨y, hy⟩ := pow_one_add ε' m
    rw [pow_succ, ih, pow_succ, pow_succ, hx, hy]
    linear_combination (x + y) * h

/-! ### Chebyshev polynomials -/

lemma cheb_eval [Algebra ℝ Q] {x ξ η : Q} (h1 : ξ * η = 1) (h2 : 2 * x = ξ + η) (n : ℕ) :
    2 * aeval x (Chebyshev.T ℝ n) = ξ ^ n + η ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simp [h2]
  | more n h0 h =>
    have e : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have e' : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e, Chebyshev.T_add_two]
    rw [e'] at h
    simp only [map_sub, map_mul, aeval_X, map_ofNat]
    linear_combination (2 * x) * h - h0 + (ξ ^ (n + 1) + η ^ (n + 1)) * h2 + (ξ ^ n + η ^ n) * h1

/-! ### Four vectors of length one -/
section four
variable {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ h : Q}

lemma e3_zero (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    z₂ * z₃ * z₄ + z₁ * z₃ * z₄ + z₁ * z₂ * z₄ + z₁ * z₂ * z₃ = 0 := by
  linear_combination (z₁ * z₂ * z₃ * z₄) * hw - (z₂ * z₃ * z₄) * h1 - (z₁ * z₃ * z₄) * h2 - (z₁ * z₂ * z₄) * h3 - (z₁ * z₂ * z₃) * h4

lemma root4 (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    z₁ ^ 4 + (z₁ * z₂ + z₁ * z₃ + z₁ * z₄ + z₂ * z₃ + z₂ * z₄ + z₃ * z₄) * z₁ ^ 2 + z₁ * z₂ * z₃ * z₄ = 0 := by
  linear_combination z₁ * e3_zero h1 h2 h3 h4 hw + z₁ ^ 3 * hz

/-- the odd power sums vanish -/
lemma odd_sum (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) (n : ℕ) :
    z₁ ^ (2 * n + 1) + z₂ ^ (2 * n + 1) + z₃ ^ (2 * n + 1) + z₄ ^ (2 * n + 1) = 0 := by
  have r1 := root4 h1 h2 h3 h4 hz hw
  have r2 := root4 h2 h1 h3 h4 (by linear_combination hz) (by linear_combination hw)
  have r3 := root4 h3 h1 h2 h4 (by linear_combination hz) (by linear_combination hw)
  have r4 := root4 h4 h1 h2 h3 (by linear_combination hz) (by linear_combination hw)
  induction n using Nat.twoStepInduction with
  | zero => linear_combination hz
  | one =>
    have e := e3_zero h1 h2 h3 h4 hw
    linear_combination 3 * e + ((z₁ + z₂ + z₃ + z₄) ^ 2 - 3 * (z₁ * z₂ + z₁ * z₃ + z₁ * z₄ + z₂ * z₃ + z₂ * z₄ + z₃ * z₄)) * hz
  | more n h0 h =>
    have e1 : 2 * (n + 1 + 1) + 1 = 2 * n + 1 + 4 := by ring
    have e2 : 2 * (n + 1) + 1 = 2 * n + 1 + 2 := by ring
    rw [e1]; rw [e2] at h
    simp only [pow_add] at h ⊢
    linear_combination (z₁ ^ (2 * n) * z₁ ^ 1) * r1 + (z₂ ^ (2 * n) * z₂ ^ 1) * r2 + (z₃ ^ (2 * n) * z₃ ^ 1) * r3 + (z₄ ^ (2 * n) * z₄ ^ 1) * r4
      - (z₁ * z₂ + z₁ * z₃ + z₁ * z₄ + z₂ * z₃ + z₂ * z₄ + z₃ * z₄) * h - (z₁ * z₂ * z₃ * z₄) * h0

/-- the two products belonging to the pairing `{1,2},{3,4}`; `2 h = 1` -/
def Up (h z₁ z₂ w₃ w₄ : Q) : Q := (h * (z₁ - z₂) * (h * (w₃ - w₄))) ^ 2
def Ap (h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q) : Q := (h * (z₁ - z₂) * (h * (w₁ - w₂))) * (h * (z₃ - z₄) * (h * (w₃ - w₄)))

lemma pair_eq (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    z₁ * w₂ + z₂ * w₁ = z₃ * w₄ + z₄ * w₃ := by
  grind

/-- `ε = U - A` is a multiple of `(z₁+z₃)(z₁+z₄)` -/
lemma eps_factor (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) :
    Up h z₁ z₂ w₃ w₄ - Ap h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ = (z₁ + z₃) * (z₁ + z₄) *
      (h ^ 4 * (z₁ - z₂) * (w₃ - w₄) * (z₁ - z₂) * (z₃ - z₄) * (w₁ * w₂ * w₃ * w₄)) := by
  have a1 : w₁ - w₂ = -(z₁ - z₂) * (w₁ * w₂) := by linear_combination (-w₁) * h2 + w₂ * h1
  have a2 : w₃ - w₄ = -(z₃ - z₄) * (w₃ * w₄) := by linear_combination (-w₃) * h4 + w₄ * h3
  have a3 : w₁ * w₂ - w₃ * w₄ = (w₁ * w₂ * w₃ * w₄) * (z₃ * z₄ - z₁ * z₂) := by
    linear_combination (-(w₁ * w₂) * (z₄ * w₄)) * h3 - (w₁ * w₂) * h4 + (w₃ * w₄) * (z₂ * w₂) * h1 + (w₃ * w₄) * h2
  have a4 : z₃ * z₄ - z₁ * z₂ = (z₁ + z₃) * (z₁ + z₄) := by linear_combination (-z₁) * hz
  rw [a4] at a3
  have a5 : (z₁ - z₂) * (w₃ - w₄) - (w₁ - w₂) * (z₃ - z₄) = (z₁ - z₂) * (z₃ - z₄) * (w₁ * w₂ - w₃ * w₄) := by
    linear_combination (z₁ - z₂) * a2 - (z₃ - z₄) * a1
  unfold Up Ap
  linear_combination (h ^ 4 * (z₁ - z₂) * (w₃ - w₄)) * a5 + (h ^ 4 * (z₁ - z₂) * (w₃ - w₄) * (z₁ - z₂) * (z₃ - z₄)) * a3

lemma s_prod (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    (z₁ + z₂) * ((z₁ + z₃) * (z₁ + z₄)) = 0 := by
  linear_combination e3_zero h1 h2 h3 h4 hw + z₁ ^ 2 * hz

lemma tau_eps (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    (z₁ + z₂) * (Up h z₁ z₂ w₃ w₄ - Ap h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄) = 0 := by
  rw [eps_factor h1 h2 h3 h4 hz, ← mul_assoc, s_prod h1 h2 h3 h4 hz hw, zero_mul]

lemma eps_A (hh : 2 * h = 1) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    (Up h z₁ z₂ w₃ w₄ - Ap h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄) * Ap h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ = Up h z₁ z₂ w₃ w₄ - Ap h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ := by
  have hs := tau_eps (h := h) h1 h2 h3 h4 hz hw
  have a1 : h * (z₁ - z₂) * (h * (w₁ - w₂)) = 1 - h ^ 2 * (z₁ + z₂) * (w₁ + w₂) := by
    linear_combination (2 * h + 1) * hh + 2 * h ^ 2 * h1 + 2 * h ^ 2 * h2
  have a2 : h * (z₃ - z₄) * (h * (w₃ - w₄)) = 1 + h ^ 2 * (z₁ + z₂) * (w₃ + w₄) := by
    linear_combination (2 * h + 1) * hh + 2 * h ^ 2 * h3 + 2 * h ^ 2 * h4 - h ^ 2 * (w₃ + w₄) * hz
  have a3 : Ap h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ = 1 + (z₁ + z₂) * (h ^ 2 * (w₃ + w₄) - h ^ 2 * (w₁ + w₂) * (1 + h ^ 2 * (z₁ + z₂) * (w₃ + w₄))) := by
    rw [Ap, a1, a2]; ring
  nth_rw 2 [a3]
  linear_combination (h ^ 2 * (w₃ + w₄) - h ^ 2 * (w₁ + w₂) * (1 + h ^ 2 * (z₁ + z₂) * (w₃ + w₄))) * hs

lemma eps_eps (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    (Up h z₁ z₃ w₂ w₄ - Ap h z₁ z₃ z₂ z₄ w₁ w₃ w₂ w₄) * (Up h z₁ z₄ w₂ w₃ - Ap h z₁ z₄ z₂ z₃ w₁ w₄ w₂ w₃) = 0 := by
  have e := tau_eps (h := h) h1 h3 h2 h4 (by linear_combination hz) (by linear_combination hw)
  rw [eps_factor h1 h4 h2 h3 (by linear_combination hz)]
  linear_combination ((z₁ + z₂) * (h ^ 4 * (z₁ - z₄) * (w₂ - w₃) * (z₁ - z₄) * (z₂ - z₃) * (w₁ * w₄ * w₂ * w₃))) * e

lemma alpha_eq (hh : 2 * h = 1) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    (z₁ * w₂) ^ 2 = 1 + (Up h z₁ z₃ w₂ w₄ - Ap h z₁ z₃ z₂ z₄ w₁ w₃ w₂ w₄) + (Up h z₁ z₄ w₂ w₃ - Ap h z₁ z₄ z₂ z₃ w₁ w₄ w₂ w₃) := by
  rw [eps_factor h1 h3 h2 h4 (by linear_combination hz), eps_factor h1 h4 h2 h3 (by linear_combination hz)]
  have hp := s_prod h1 h2 h3 h4 hz hw
  have h16 : 16 * h ^ 4 = 1 := by linear_combination (2 * h + 1) * (4 * h ^ 2 + 1) * hh
  have a2 : w₂ - w₄ = -(z₂ - z₄) * (w₂ * w₄) := by linear_combination (-w₂) * h4 + w₄ * h2
  have a3 : w₂ - w₃ = -(z₂ - z₃) * (w₂ * w₃) := by linear_combination (-w₂) * h3 + w₃ * h2
  have p1 : (z₁ * w₁) * (z₂ * w₂) * (z₃ * w₃) ^ 2 * (z₄ * w₄) ^ 2 = 1 := by rw [h1, h2, h3, h4]; ring
  have p2 : (z₂ * w₂) * (z₃ * w₃) = 1 := by rw [h2, h3]; ring
  have p3 : (z₂ * w₂) * (z₄ * w₄) = 1 := by rw [h2, h4]; ring
  have a4 : z₄ = -(z₁ + z₂ + z₃) := by linear_combination hz
  have key : (z₁ + z₂) * (16 * (z₁ - z₂) * z₃ * z₄ * (z₁ * z₂ * z₃ * z₄) + (z₁ + z₄) * (z₁ - z₃) ^ 2 * (z₂ - z₄) ^ 2 * z₂ * z₃
      + (z₁ + z₃) * (z₁ - z₄) ^ 2 * (z₂ - z₃) ^ 2 * z₂ * z₄) = 0 := by
    rw [a4] at hp ⊢
    linear_combination (z₂*(4*z₁^3*z₂ - 11*z₁^3*z₃ + 8*z₁^2*z₂^2 - 12*z₁^2*z₂*z₃ - 9*z₁^2*z₃^2 + 5*z₁*z₂^3 - z₁*z₂^2*z₃ + 3*z₁*z₂*z₃^2 + 4*z₁*z₃^3
      + z₂^4 + 2*z₂^2*z₃^2 + 4*z₂*z₃^3 + 2*z₃^4)) * hp
  have h2' : (z₁ * w₂) ^ 2 - 1 = (z₁ + z₂) * ((z₁ - z₂) * w₂ ^ 2) := by linear_combination (z₂ * w₂ + 1) * h2
  have goal' : (z₁ + z₂) * ((z₁ - z₂) * w₂ ^ 2) = (z₁ + z₂) * (z₁ + z₄) * (h ^ 4 * (z₁ - z₃) * (-(z₂ - z₄) * (w₂ * w₄)) * (z₁ - z₃) * (z₂ - z₄) * (w₁ * w₃ * w₂ * w₄))
      + (z₁ + z₂) * (z₁ + z₃) * (h ^ 4 * (z₁ - z₄) * (-(z₂ - z₃) * (w₂ * w₃)) * (z₁ - z₄) * (z₂ - z₃) * (w₁ * w₄ * w₂ * w₃)) := by
    linear_combination (h ^ 4 * w₂ ^ 2 * w₃ * w₄ * (w₁ * w₂ * w₃ * w₄)) * key - ((z₁ + z₂) * ((z₁ - z₂) * w₂ ^ 2)) * p1
      - ((z₁ + z₂) * (z₁ - z₂) * w₂ ^ 2 * ((z₁ * w₁) * (z₂ * w₂) * (z₃ * w₃) ^ 2 * (z₄ * w₄) ^ 2)) * h16
      - (h ^ 4 * (z₁ + z₂) * (z₁ + z₄) * (z₁ - z₃) ^ 2 * (z₂ - z₄) ^ 2 * w₂ * w₄ * (w₁ * w₂ * w₃ * w₄)) * p2
      - (h ^ 4 * (z₁ + z₂) * (z₁ + z₃) * (z₁ - z₄) ^ 2 * (z₂ - z₃) ^ 2 * w₂ * w₃ * (w₁ * w₂ * w₃ * w₄)) * p3
  rw [a2, a3]
  linear_combination h2' + goal'

/-- the angular remainder of the pairing `{1,2},{3,4}` -/
def Rem (h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q) (m : ℕ) : Q :=
  (h * (z₁ - z₂) * (h * (w₃ - w₄))) ^ (2 * m) + (h * (w₁ - w₂) * (h * (z₃ - z₄))) ^ (2 * m)
    - 2 * ((h * (z₁ - z₂) * (h * (w₁ - w₂))) * (h * (z₃ - z₄) * (h * (w₃ - w₄)))) ^ m

lemma rem_eq (hh : 2 * h = 1) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) (m : ℕ) :
    Rem h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m = (1 + (Up h z₁ z₂ w₃ w₄ - Ap h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄)) ^ m
      + (1 + (Up h w₁ w₂ z₃ z₄ - Ap h w₁ w₂ w₃ w₄ z₁ z₂ z₃ z₄)) ^ m - 2 := by
  have e1 := pow_eps (eps_A hh h1 h2 h3 h4 hz hw) m
  have e2 := pow_eps (eps_A (z₁ := w₁) (z₂ := w₂) (z₃ := w₃) (z₄ := w₄) (w₁ := z₁) (w₂ := z₂) (w₃ := z₃) (w₄ := z₄) hh
    (by rw [mul_comm, h1]) (by rw [mul_comm, h2]) (by rw [mul_comm, h3]) (by rw [mul_comm, h4]) hw hz) m
  rw [add_sub_cancel] at e1 e2
  have e3 : Ap h w₁ w₂ w₃ w₄ z₁ z₂ z₃ z₄ = Ap h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ := by unfold Ap; ring
  rw [e3] at e2 ⊢
  rw [Rem, pow_mul, pow_mul]
  have e4 : (h * (z₁ - z₂) * (h * (w₃ - w₄))) ^ 2 = Up h z₁ z₂ w₃ w₄ := rfl
  have e5 : (h * (w₁ - w₂) * (h * (z₃ - z₄))) ^ 2 = Up h w₁ w₂ z₃ z₄ := rfl
  have e6 : (h * (z₁ - z₂) * (h * (w₁ - w₂))) * (h * (z₃ - z₄) * (h * (w₃ - w₄))) = Ap h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ := rfl
  rw [e4, e5, e6, e1, e2]; ring

lemma tau_rem (hh : 2 * h = 1) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) (m : ℕ) :
    (z₁ + z₂) * (w₁ + w₂) * Rem h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m = 0 := by
  rw [rem_eq hh h1 h2 h3 h4 hz hw]
  obtain ⟨x, hx⟩ := pow_one_add (Up h z₁ z₂ w₃ w₄ - Ap h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄) m
  obtain ⟨y, hy⟩ := pow_one_add (Up h w₁ w₂ z₃ z₄ - Ap h w₁ w₂ w₃ w₄ z₁ z₂ z₃ z₄) m
  have t1 := tau_eps (h := h) h1 h2 h3 h4 hz hw
  have t2 := tau_eps (h := h) (z₁ := w₁) (z₂ := w₂) (z₃ := w₃) (z₄ := w₄) (w₁ := z₁) (w₂ := z₂) (w₃ := z₃) (w₄ := z₄)
    (by rw [mul_comm, h1]) (by rw [mul_comm, h2]) (by rw [mul_comm, h3]) (by rw [mul_comm, h4]) hw hz
  rw [hx, hy]
  linear_combination ((w₁ + w₂) * x) * t1 + ((z₁ + z₂) * y) * t2

lemma alpha_pow (hh : 2 * h = 1) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) (m : ℕ) :
    (z₁ * w₂) ^ (2 * m) + (w₁ * z₂) ^ (2 * m) = 2 + Rem h z₁ z₃ z₂ z₄ w₁ w₃ w₂ w₄ m + Rem h z₁ z₄ z₂ z₃ w₁ w₄ w₂ w₃ m := by
  rw [rem_eq hh h1 h3 h2 h4 (by linear_combination hz) (by linear_combination hw), rem_eq hh h1 h4 h2 h3 (by linear_combination hz) (by linear_combination hw)]
  have h1' : w₁ * z₁ = 1 := by rw [mul_comm, h1]
  have h2' : w₂ * z₂ = 1 := by rw [mul_comm, h2]
  have h3' : w₃ * z₃ = 1 := by rw [mul_comm, h3]
  have h4' : w₄ * z₄ = 1 := by rw [mul_comm, h4]
  rw [pow_mul, pow_mul, alpha_eq hh h1 h2 h3 h4 hz hw, alpha_eq hh h1' h2' h3' h4' hw hz,
    pow_two_eps (eps_eps h1 h2 h3 h4 hz hw), pow_two_eps (eps_eps h1' h2' h3' h4' hw hz)]
  ring

lemma cheb_even [Algebra ℝ Q] (hh : 2 * h = 1) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) (m : ℕ) :
    aeval (h * (z₁ * w₂ + w₁ * z₂)) (Chebyshev.T ℝ (2 * m : ℕ)) + aeval (h * (z₁ * w₃ + w₁ * z₃)) (Chebyshev.T ℝ (2 * m : ℕ))
      + aeval (h * (z₁ * w₄ + w₁ * z₄)) (Chebyshev.T ℝ (2 * m : ℕ))
      = 3 + Rem h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m + Rem h z₁ z₃ z₂ z₄ w₁ w₃ w₂ w₄ m + Rem h z₁ z₄ z₂ z₃ w₁ w₄ w₂ w₃ m := by
  have c2 := cheb_eval (x := h * (z₁ * w₂ + w₁ * z₂)) (ξ := z₁ * w₂) (η := w₁ * z₂) (by linear_combination (z₂ * w₂) * h1 + h2) (by linear_combination (z₁ * w₂ + w₁ * z₂) * hh) (2 * m)
  have c3 := cheb_eval (x := h * (z₁ * w₃ + w₁ * z₃)) (ξ := z₁ * w₃) (η := w₁ * z₃) (by linear_combination (z₃ * w₃) * h1 + h3) (by linear_combination (z₁ * w₃ + w₁ * z₃) * hh) (2 * m)
  have c4 := cheb_eval (x := h * (z₁ * w₄ + w₁ * z₄)) (ξ := z₁ * w₄) (η := w₁ * z₄) (by linear_combination (z₄ * w₄) * h1 + h4) (by linear_combination (z₁ * w₄ + w₁ * z₄) * hh) (2 * m)
  rw [alpha_pow hh h1 h2 h3 h4 hz hw] at c2
  rw [alpha_pow hh h1 h3 h2 h4 (by linear_combination hz) (by linear_combination hw)] at c3
  rw [alpha_pow hh h1 h4 h2 h3 (by linear_combination hz) (by linear_combination hw)] at c4
  have s1 : Rem h z₁ z₄ z₃ z₂ w₁ w₄ w₃ w₂ m = Rem h z₁ z₄ z₂ z₃ w₁ w₄ w₂ w₃ m := by
    unfold Rem
    rw [show h * (z₁ - z₄) * (h * (w₃ - w₂)) = -(h * (z₁ - z₄) * (h * (w₂ - w₃))) by ring, show h * (w₁ - w₄) * (h * (z₃ - z₂)) = -(h * (w₁ - w₄) * (h * (z₂ - z₃))) by ring,
      (even_two_mul m).neg_pow, (even_two_mul m).neg_pow]; ring
  have s2 : Rem h z₁ z₂ z₄ z₃ w₁ w₂ w₄ w₃ m = Rem h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m := by
    unfold Rem
    rw [show h * (z₁ - z₂) * (h * (w₄ - w₃)) = -(h * (z₁ - z₂) * (h * (w₃ - w₄))) by ring, show h * (w₁ - w₂) * (h * (z₄ - z₃)) = -(h * (w₁ - w₂) * (h * (z₃ - z₄))) by ring,
      (even_two_mul m).neg_pow, (even_two_mul m).neg_pow]; ring
  have s3 : Rem h z₁ z₃ z₄ z₂ w₁ w₃ w₄ w₂ m = Rem h z₁ z₃ z₂ z₄ w₁ w₃ w₂ w₄ m := by
    unfold Rem
    rw [show h * (z₁ - z₃) * (h * (w₄ - w₂)) = -(h * (z₁ - z₃) * (h * (w₂ - w₄))) by ring, show h * (w₁ - w₃) * (h * (z₄ - z₂)) = -(h * (w₁ - w₃) * (h * (z₂ - z₄))) by ring,
      (even_two_mul m).neg_pow, (even_two_mul m).neg_pow]; ring
  rw [s1] at c3
  rw [s2, s3] at c4
  linear_combination h * c2 + h * c3 + h * c4 - (aeval (h * (z₁ * w₂ + w₁ * z₂)) (Chebyshev.T ℝ (2 * m : ℕ)) + aeval (h * (z₁ * w₃ + w₁ * z₃)) (Chebyshev.T ℝ (2 * m : ℕ))
      + aeval (h * (z₁ * w₄ + w₁ * z₄)) (Chebyshev.T ℝ (2 * m : ℕ)) - 3 - Rem h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m - Rem h z₁ z₃ z₂ z₄ w₁ w₃ w₂ w₄ m - Rem h z₁ z₄ z₂ z₃ w₁ w₄ w₂ w₃ m) * hh

lemma cheb_odd [Algebra ℝ Q] (hh : 2 * h = 1) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = 1) (h4 : z₄ * w₄ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) (m : ℕ) :
    aeval (h * (z₁ * w₂ + w₁ * z₂)) (Chebyshev.T ℝ (2 * m + 1 : ℕ)) + aeval (h * (z₁ * w₃ + w₁ * z₃)) (Chebyshev.T ℝ (2 * m + 1 : ℕ))
      + aeval (h * (z₁ * w₄ + w₁ * z₄)) (Chebyshev.T ℝ (2 * m + 1 : ℕ)) = -1 := by
  have c2 := cheb_eval (x := h * (z₁ * w₂ + w₁ * z₂)) (ξ := z₁ * w₂) (η := w₁ * z₂) (by linear_combination (z₂ * w₂) * h1 + h2) (by linear_combination (z₁ * w₂ + w₁ * z₂) * hh) (2 * m + 1)
  have c3 := cheb_eval (x := h * (z₁ * w₃ + w₁ * z₃)) (ξ := z₁ * w₃) (η := w₁ * z₃) (by linear_combination (z₃ * w₃) * h1 + h3) (by linear_combination (z₁ * w₃ + w₁ * z₃) * hh) (2 * m + 1)
  have c4 := cheb_eval (x := h * (z₁ * w₄ + w₁ * z₄)) (ξ := z₁ * w₄) (η := w₁ * z₄) (by linear_combination (z₄ * w₄) * h1 + h4) (by linear_combination (z₁ * w₄ + w₁ * z₄) * hh) (2 * m + 1)
  have hs := odd_sum h1 h2 h3 h4 hz hw m
  have ht := odd_sum (z₁ := w₁) (z₂ := w₂) (z₃ := w₃) (z₄ := w₄) (w₁ := z₁) (w₂ := z₂) (w₃ := z₃) (w₄ := z₄)
    (by rw [mul_comm, h1]) (by rw [mul_comm, h2]) (by rw [mul_comm, h3]) (by rw [mul_comm, h4]) hw hz m
  have g1 : z₁ ^ (2 * m + 1) * w₁ ^ (2 * m + 1) = 1 := by rw [← mul_pow, h1, one_pow]
  simp only [mul_pow] at c2 c3 c4
  have key : 2 * (aeval (h * (z₁ * w₂ + w₁ * z₂)) (Chebyshev.T ℝ (2 * m + 1 : ℕ)) + aeval (h * (z₁ * w₃ + w₁ * z₃)) (Chebyshev.T ℝ (2 * m + 1 : ℕ))
      + aeval (h * (z₁ * w₄ + w₁ * z₄)) (Chebyshev.T ℝ (2 * m + 1 : ℕ))) = -2 := by
    linear_combination c2 + c3 + c4 + (w₁ ^ (2 * m + 1)) * hs + (z₁ ^ (2 * m + 1)) * ht - 2 * g1
  linear_combination h * key - (aeval (h * (z₁ * w₂ + w₁ * z₂)) (Chebyshev.T ℝ (2 * m + 1 : ℕ)) + aeval (h * (z₁ * w₃ + w₁ * z₃)) (Chebyshev.T ℝ (2 * m + 1 : ℕ))
      + aeval (h * (z₁ * w₄ + w₁ * z₄)) (Chebyshev.T ℝ (2 * m + 1 : ℕ)) + 1) * hh

end four

/-! ### Two vectors of length one, two of squared length `r` -/
section mixed
variable {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ h R S : Q}

/-- the deviation from the mirror position -/
def Kap (R z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q) : Q := (z₁ * w₃ + w₁ * z₃) * (z₁ * w₄ + w₁ * z₄) - ((z₁ + z₂) * (w₁ + w₂) * (1 + R) - 4 * R)

lemma mix_sum (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    (z₁ * w₃ + w₁ * z₃) + (z₁ * w₄ + w₁ * z₄) = -((z₁ + z₂) * (w₁ + w₂)) := by
  linear_combination z₁ * hw + w₁ * hz - h1 + h2

lemma mix_mu (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = R) (h4 : z₄ * w₄ = R) (hR : R * S = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    (z₁ + z₂) * (w₁ * w₂ - S * (w₃ * w₄)) = 0 := by
  linear_combination hw + w₂ * h1 + w₁ * h2 + S * w₄ * h3 + S * w₃ * h4 - (S * (w₃ * w₄)) * hz + (w₃ + w₄) * hR

lemma mix_kap (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = R) (h4 : z₄ * w₄ = R) (hR : R * S = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    (z₁ + z₂) * (w₁ + w₂) * Kap R z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ = 0 := by
  unfold Kap
  grind

lemma mix_v (hh : 2 * h = 1) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = R) (h4 : z₄ * w₄ = R) (hR : R * S = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    R - h ^ 2 * (z₁ * w₃ + w₁ * z₃) ^ 2 - h ^ 2 * ((w₁ * z₃ - z₁ * w₃) * (w₂ * z₄ - z₂ * w₄)) = h * Kap R z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ := by
  unfold Kap
  grind

/-- `U` and `A` for the pairing `{1,2},{3,4}` -/
def Um (S h z₁ z₂ w₃ w₄ : Q) : Q := (h * (z₁ - z₂) * (h * (w₃ - w₄))) ^ 2 * S
def Am (S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q) : Q := (h * (z₁ - z₂) * (h * (w₁ - w₂))) * (h * (z₃ - z₄) * (h * (w₃ - w₄))) * S

lemma mix_factor (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = R) (h4 : z₄ * w₄ = R) (hR : R * S = 1) :
    Um S h z₁ z₂ w₃ w₄ - Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ = (w₁ * w₂ - S * (w₃ * w₄)) * (h ^ 4 * S * (z₁ - z₂) ^ 2 * (w₃ - w₄) * (z₃ - z₄)) := by
  have a1 : w₁ - w₂ = -(z₁ - z₂) * (w₁ * w₂) := by linear_combination (-w₁) * h2 + w₂ * h1
  have a2 : w₃ - w₄ = -(z₃ - z₄) * (S * (w₃ * w₄)) := by linear_combination (-(S * w₃)) * h4 + (S * w₄) * h3 - (w₃ - w₄) * hR
  have a5 : (z₁ - z₂) * (w₃ - w₄) - (w₁ - w₂) * (z₃ - z₄) = (z₁ - z₂) * (z₃ - z₄) * (w₁ * w₂ - S * (w₃ * w₄)) := by
    linear_combination (z₁ - z₂) * a2 - (z₃ - z₄) * a1
  unfold Um Am
  linear_combination (h ^ 4 * S * (z₁ - z₂) * (w₃ - w₄)) * a5

lemma mix_tau (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = R) (h4 : z₄ * w₄ = R) (hR : R * S = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    (z₁ + z₂) * (Um S h z₁ z₂ w₃ w₄ - Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄) = 0 := by
  rw [mix_factor h1 h2 h3 h4 hR, ← mul_assoc, mix_mu h1 h2 h3 h4 hR hz hw, zero_mul]

lemma mix_A (hh : 2 * h = 1) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = R) (h4 : z₄ * w₄ = R) (hR : R * S = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    (Um S h z₁ z₂ w₃ w₄ - Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄) * Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ = Um S h z₁ z₂ w₃ w₄ - Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ := by
  have hs := mix_tau (h := h) h1 h2 h3 h4 hR hz hw
  have a1 : h * (z₁ - z₂) * (h * (w₁ - w₂)) = 1 - h ^ 2 * (z₁ + z₂) * (w₁ + w₂) := by
    linear_combination (2 * h + 1) * hh + 2 * h ^ 2 * h1 + 2 * h ^ 2 * h2
  have a2 : h * (z₃ - z₄) * (h * (w₃ - w₄)) * S = 1 + h ^ 2 * (z₁ + z₂) * (w₃ + w₄) * S := by
    linear_combination (2 * h + 1) * hh + 2 * h ^ 2 * S * h3 + 2 * h ^ 2 * S * h4 - h ^ 2 * (w₃ + w₄) * S * hz + 4 * h ^ 2 * hR
  have a3 : Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ = 1 + (z₁ + z₂) * (h ^ 2 * (w₃ + w₄) * S - h ^ 2 * (w₁ + w₂) * (1 + h ^ 2 * (z₁ + z₂) * (w₃ + w₄) * S)) := by
    rw [Am, mul_assoc, a1, a2]; ring
  nth_rw 2 [a3]
  linear_combination (h ^ 2 * (w₃ + w₄) * S - h ^ 2 * (w₁ + w₂) * (1 + h ^ 2 * (z₁ + z₂) * (w₃ + w₄) * S)) * hs

lemma mix_inv (hh : 2 * h = 1) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = R) (h4 : z₄ * w₄ = R) (hR : R * S = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    (1 + (Um S h z₁ z₂ w₃ w₄ - Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄)) * (1 + (Um S h w₁ w₂ z₃ z₄ - Am S h w₁ w₂ w₃ w₄ z₁ z₂ z₃ z₄)) = 1 := by
  have hA := mix_A hh h1 h2 h3 h4 hR hz hw
  have hA' := mix_A (h := h) (z₁ := w₁) (z₂ := w₂) (z₃ := w₃) (z₄ := w₄) (w₁ := z₁) (w₂ := z₂) (w₃ := z₃) (w₄ := z₄) hh
    (by rw [mul_comm, h1]) (by rw [mul_comm, h2]) (by rw [mul_comm, h3]) (by rw [mul_comm, h4]) hR hw hz
  have e3 : Am S h w₁ w₂ w₃ w₄ z₁ z₂ z₃ z₄ = Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ := by unfold Am; ring
  rw [e3] at hA' ⊢
  have e4 : Um S h z₁ z₂ w₃ w₄ * Um S h w₁ w₂ z₃ z₄ = Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ ^ 2 := by unfold Um Am; ring
  linear_combination e4 - hA - hA'

lemma mix_two (hh : 2 * h = 1) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = R) (h4 : z₄ * w₄ = R) (hR : R * S = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    (Um S h z₁ z₂ w₃ w₄ - Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄) + (Um S h w₁ w₂ z₃ z₄ - Am S h w₁ w₂ w₃ w₄ z₁ z₂ z₃ z₄) = -(S * Kap R z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄) := by
  unfold Kap Um Am
  grind

/-- the angular remainder in the mixed case -/
def RemM (S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q) (m : ℕ) : Q :=
  (h * (z₁ - z₂) * (h * (w₃ - w₄))) ^ (2 * m) * S ^ m + (h * (w₁ - w₂) * (h * (z₃ - z₄))) ^ (2 * m) * S ^ m
    - 2 * (((h * (z₁ - z₂) * (h * (w₁ - w₂))) * (h * (z₃ - z₄) * (h * (w₃ - w₄)))) ^ m * S ^ m)

lemma remM_eq [Algebra ℝ Q] (hh : 2 * h = 1) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = R) (h4 : z₄ * w₄ = R) (hR : R * S = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) (m : ℕ) :
    RemM S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m = 2 * aeval (1 - h * S * Kap R z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄) (Chebyshev.T ℝ m) - 2 := by
  have e1 := pow_eps (mix_A hh h1 h2 h3 h4 hR hz hw) m
  have e2 := pow_eps (mix_A (z₁ := w₁) (z₂ := w₂) (z₃ := w₃) (z₄ := w₄) (w₁ := z₁) (w₂ := z₂) (w₃ := z₃) (w₄ := z₄) hh
    (by rw [mul_comm, h1]) (by rw [mul_comm, h2]) (by rw [mul_comm, h3]) (by rw [mul_comm, h4]) hR hw hz) m
  rw [add_sub_cancel] at e1 e2
  have e3 : Am S h w₁ w₂ w₃ w₄ z₁ z₂ z₃ z₄ = Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ := by unfold Am; ring
  have hi := mix_inv hh h1 h2 h3 h4 hR hz hw
  have ht := mix_two hh h1 h2 h3 h4 hR hz hw
  rw [e3] at e2 hi ht
  rw [cheb_eval hi (by linear_combination (-1 : Q) * ht - S * Kap R z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ * hh) m]
  have e4 : (h * (z₁ - z₂) * (h * (w₃ - w₄))) ^ (2 * m) * S ^ m = Um S h z₁ z₂ w₃ w₄ ^ m := by rw [Um, mul_pow _ S, pow_mul]
  have e5 : (h * (w₁ - w₂) * (h * (z₃ - z₄))) ^ (2 * m) * S ^ m = Um S h w₁ w₂ z₃ z₄ ^ m := by rw [Um, mul_pow _ S, pow_mul]
  have e6 : ((h * (z₁ - z₂) * (h * (w₁ - w₂))) * (h * (z₃ - z₄) * (h * (w₃ - w₄)))) ^ m * S ^ m = Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ ^ m := by rw [Am, mul_pow _ S]
  rw [RemM, e4, e5, e6, e1, e2]; ring

lemma remM_tau (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = R) (h4 : z₄ * w₄ = R) (hR : R * S = 1) (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) (hh : 2 * h = 1) (m : ℕ) :
    (z₁ + z₂) * (w₁ + w₂) * RemM S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m = 0 := by
  have e1 := pow_eps (mix_A hh h1 h2 h3 h4 hR hz hw) m
  have e2 := pow_eps (mix_A (z₁ := w₁) (z₂ := w₂) (z₃ := w₃) (z₄ := w₄) (w₁ := z₁) (w₂ := z₂) (w₃ := z₃) (w₄ := z₄) hh
    (by rw [mul_comm, h1]) (by rw [mul_comm, h2]) (by rw [mul_comm, h3]) (by rw [mul_comm, h4]) hR hw hz) m
  rw [add_sub_cancel] at e1 e2
  have e3 : Am S h w₁ w₂ w₃ w₄ z₁ z₂ z₃ z₄ = Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ := by unfold Am; ring
  have t1 := mix_tau (h := h) h1 h2 h3 h4 hR hz hw
  have t2 := mix_tau (h := h) (z₁ := w₁) (z₂ := w₂) (z₃ := w₃) (z₄ := w₄) (w₁ := z₁) (w₂ := z₂) (w₃ := z₃) (w₄ := z₄)
    (by rw [mul_comm, h1]) (by rw [mul_comm, h2]) (by rw [mul_comm, h3]) (by rw [mul_comm, h4]) hR hw hz
  obtain ⟨x, hx⟩ := pow_one_add (Um S h z₁ z₂ w₃ w₄ - Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄) m
  obtain ⟨y, hy⟩ := pow_one_add (Um S h w₁ w₂ z₃ z₄ - Am S h w₁ w₂ w₃ w₄ z₁ z₂ z₃ z₄) m
  rw [hx] at e1; rw [hy] at e2
  rw [e3] at e2 t2
  have e4 : (h * (z₁ - z₂) * (h * (w₃ - w₄))) ^ (2 * m) * S ^ m = Um S h z₁ z₂ w₃ w₄ ^ m := by rw [Um, mul_pow _ S, pow_mul]
  have e5 : (h * (w₁ - w₂) * (h * (z₃ - z₄))) ^ (2 * m) * S ^ m = Um S h w₁ w₂ z₃ z₄ ^ m := by rw [Um, mul_pow _ S, pow_mul]
  have e6 : ((h * (z₁ - z₂) * (h * (w₁ - w₂))) * (h * (z₃ - z₄) * (h * (w₃ - w₄)))) ^ m * S ^ m = Am S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ ^ m := by rw [Am, mul_pow _ S]
  rw [RemM, e4, e5, e6, e1, e2]
  linear_combination ((w₁ + w₂) * x) * t1 + ((z₁ + z₂) * y) * t2

end mixed

/-! ### Power sums of the two roots of `X² - e₁ X + e₂` -/

/-- power sums of two roots -/
def Ps (e₁ e₂ : Q) : ℕ → Q
  | 0 => 2
  | 1 => e₁
  | n + 2 => e₁ * Ps e₁ e₂ (n + 1) - e₂ * Ps e₁ e₂ n

lemma Ps_eq (a b : Q) (n : ℕ) : Ps (a + b) (a * b) n = a ^ n + b ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Ps]; ring
  | one => simp [Ps]
  | more n h0 h => rw [Ps, h0, h]; ring

lemma Ps_kill {τ κ a b : Q} (h : τ * κ = 0) (n : ℕ) : κ * Ps (-τ) (τ * a - b + κ) n = κ * Ps 0 (κ - b) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Ps]
  | one => simp only [Ps]; linear_combination (-1 : Q) * h
  | more n h0 h' => simp only [Ps]; linear_combination (-(Ps (-τ) (τ * a - b + κ) (n + 1)) - a * Ps (-τ) (τ * a - b + κ) n) * h - (κ - b) * h0

lemma Ps_split {τ κ a b : Q} (h : τ * κ = 0) (n : ℕ) : (∃ x, Ps 0 (κ - b) n - Ps 0 (-b) n = κ * x) ∧
    Ps (-τ) (τ * a - b + κ) n = Ps (-τ) (τ * a - b) n + Ps 0 (κ - b) n - Ps 0 (-b) n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨⟨0, by simp [Ps]⟩, by simp [Ps]⟩
  | one => exact ⟨⟨0, by simp [Ps]⟩, by simp [Ps]⟩
  | more n h0 h' =>
    obtain ⟨⟨x, hx⟩, e0⟩ := h0
    obtain ⟨⟨y, hy⟩, e1⟩ := h'
    have hk := Ps_kill (a := a) (b := b) h n
    refine ⟨⟨-Ps 0 (κ - b) n + b * x, ?_⟩, ?_⟩
    · simp only [Ps]; linear_combination b * hx
    · simp only [Ps]
      have t1 : τ * (Ps 0 (κ - b) n - Ps 0 (-b) n) = 0 := by rw [hx, ← mul_assoc, h, zero_mul]
      have t2 : τ * (Ps 0 (κ - b) (n + 1) - Ps 0 (-b) (n + 1)) = 0 := by rw [hy, ← mul_assoc, h, zero_mul]
      linear_combination (-τ) * e1 - (τ * a - b) * e0 - t2 - a * t1 - hk

lemma Ps_even (s : Q) (n : ℕ) : Ps 0 (-s) (2 * n) = 2 * s ^ n ∧ Ps 0 (-s) (2 * n + 1) = 0 := by
  induction n with
  | zero => simp [Ps]
  | succ n ih =>
    constructor
    · rw [show 2 * (n + 1) = 2 * n + 2 by ring, Ps, ih.1]; ring
    · rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, Ps, ih.2]; ring

/-- the value of a polynomial summed over the two roots -/
noncomputable def Ls [Algebra ℝ Q] (e₁ e₂ : Q) : ℝ[X] →ₗ[ℝ] Q := Polynomial.lsum fun n => LinearMap.toSpanSingleton ℝ Q (Ps e₁ e₂ n)

section Ls
variable [Algebra ℝ Q]

lemma Ls_mon (e₁ e₂ : Q) (n : ℕ) (c : ℝ) : Ls e₁ e₂ (monomial n c) = c • Ps e₁ e₂ n := by
  rw [Ls, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]; rfl

lemma Ls_eq (a b : Q) (F : ℝ[X]) : Ls (a + b) (a * b) F = aeval a F + aeval b F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]; ring
  | monomial n c => rw [Ls_mon, Ps_eq, aeval_monomial, aeval_monomial, Algebra.smul_def]; ring

lemma Ls_even (s : Q) (F : ℝ[X]) : Ls 0 (-s) (F.comp (X ^ 2)) = 2 * aeval s F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, map_add, hp, hq, map_add]; ring
  | monomial n c => rw [monomial_comp, ← pow_mul, C_mul_X_pow_eq_monomial, Ls_mon, (Ps_even s n).1, aeval_monomial, Algebra.smul_def]; ring

lemma Ls_odd (s : Q) (F : ℝ[X]) : Ls 0 (-s) (X * F.comp (X ^ 2)) = 0 := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, mul_add, map_add, hp, hq, add_zero]
  | monomial n c =>
    rw [monomial_comp, ← pow_mul, show (X : ℝ[X]) * (C c * X ^ (2 * n)) = C c * X ^ (2 * n + 1) by ring, C_mul_X_pow_eq_monomial, Ls_mon, (Ps_even s n).2, smul_zero]

lemma Ls_split {τ κ a b : Q} (h : τ * κ = 0) (F : ℝ[X]) :
    Ls (-τ) (τ * a - b + κ) F = Ls (-τ) (τ * a - b) F + Ls 0 (κ - b) F - Ls 0 (-b) F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | monomial n c => simp only [Ls_mon, (Ps_split h n).2, smul_add, smul_sub]

lemma Ls_kill {τ κ a b : Q} (h : τ * κ = 0) (F : ℝ[X]) : κ * Ls (-τ) (τ * a - b + κ) F = κ * Ls 0 (κ - b) F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial n c => simp only [Ls_mon, mul_smul_comm, Ps_kill h n]

end Ls

/-- the polynomial `h_D((a+b)²) + h_D((b-a)²)` in `τ` -/
noncomputable def mirror (r : ℝ) (D : ℝ[X]) : ℝ[X] := Ls (-X) (X * C (1 + r) - C (4 * r)) D

lemma aeval_Ps [Algebra ℝ Q] (e₁ e₂ : ℝ[X]) (τ : Q) (n : ℕ) : aeval τ (Ps e₁ e₂ n) = Ps (aeval τ e₁) (aeval τ e₂) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [Ps, map_ofNat]
  | one => simp [Ps]
  | more n h0 h => simp only [Ps, map_sub, map_mul, h0, h]

lemma aeval_mirror [Algebra ℝ Q] (r : ℝ) (D : ℝ[X]) (τ : Q) :
    aeval τ (mirror r D) = Ls (-τ) (τ * algebraMap ℝ Q (1 + r) - algebraMap ℝ Q (4 * r)) D := by
  induction D using Polynomial.induction_on' with
  | add p q hp hq => rw [mirror] at hp hq ⊢; rw [(Ls (-X) (X * C (1 + r) - C (4 * r))).map_add, _root_.map_add (aeval τ), hp, hq, (Ls (-τ) (τ * algebraMap ℝ Q (1 + r) - algebraMap ℝ Q (4 * r))).map_add]
  | monomial n c => rw [mirror, Ls_mon, Ls_mon, map_smul, aeval_Ps]; simp

/-! ### The four quadruple types -/

section main
variable [Algebra ℝ Q] {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q} {r : ℝ}

lemma half_eq : 2 * algebraMap ℝ Q (1 / 2) = 1 := by
  rw [← map_ofNat (algebraMap ℝ Q) 2, ← map_mul]; norm_num

lemma p_kill {x y : Q} {p : ℝ[X]} (hp : p.eval 0 = 1) (h : x * y = 0) : aeval x p * y = y := by
  have h1 : ∃ g : ℝ[X], p = 1 + X * g := by
    obtain ⟨g, hg⟩ := X_dvd_iff.2 (show (p - 1).coeff 0 = 0 by rw [coeff_zero_eq_eval_zero]; simp [hp])
    exact ⟨g, by rw [← hg]; ring⟩
  obtain ⟨g, rfl⟩ := h1
  simp only [map_add, map_mul, map_one, aeval_X]
  linear_combination (aeval x g) * h

/-- **two short and two long vectors** -/
theorem mixed_identity (hr : 0 < r) (h1 : z₁ * w₁ = 1) (h2 : z₂ * w₂ = 1) (h3 : z₃ * w₃ = algebraMap ℝ Q r) (h4 : z₄ * w₄ = algebraMap ℝ Q r)
    (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0)
    {De Do δe δo p : ℝ[X]} {M : ℕ} {e κ : ℕ → ℝ} (hκ : ∀ m, m ≠ 0 → κ m = -2 * e m) (hp : p.eval 0 = 1)
    (hE : ∑ m ∈ Finset.range M, C (e m) * (Chebyshev.T ℝ m).comp (C (1 / (2 * r)) * X - 1) = De + 2 * (C r - C (1 / 4) * X) * δe) (T : ℝ) :
    aeval ((z₁ + z₂) * (w₁ + w₂)) (C T - mirror r (De.comp (X ^ 2) + X * Do.comp (X ^ 2)))
      + algebraMap ℝ Q (1 / 2) * aeval (z₁ * w₃ + w₁ * z₃) (2 * (De.comp (X ^ 2) + X * Do.comp (X ^ 2)) + 2 * (C r - C (1 / 4) * X ^ 2) * (δe.comp (X ^ 2) + X * δo.comp (X ^ 2)))
      + algebraMap ℝ Q (1 / 2) * aeval (z₁ * w₄ + w₁ * z₄) (2 * (De.comp (X ^ 2) + X * Do.comp (X ^ 2)) + 2 * (C r - C (1 / 4) * X ^ 2) * (δe.comp (X ^ 2) + X * δo.comp (X ^ 2)))
      - algebraMap ℝ Q (1 / 4) * aeval (z₁ * w₃ + w₁ * z₃) (δe.comp (X ^ 2) + X * δo.comp (X ^ 2)) * ((w₁ * z₃ - z₁ * w₃) * (w₂ * z₄ - z₂ * w₄))
      - algebraMap ℝ Q (1 / 4) * aeval (z₁ * w₄ + w₁ * z₄) (δe.comp (X ^ 2) + X * δo.comp (X ^ 2)) * ((w₁ * z₄ - z₁ * w₄) * (w₂ * z₃ - z₂ * w₃))
      + aeval ((z₁ + z₂) * (w₁ + w₂)) p * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ m / 2) * RemM (algebraMap ℝ Q (1 / r)) (algebraMap ℝ Q (1 / 2)) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m
      = algebraMap ℝ Q T := by
  have hR : algebraMap ℝ Q r * algebraMap ℝ Q (1 / r) = 1 := by rw [← map_mul, mul_one_div_cancel hr.ne', map_one]
  have hh : 2 * algebraMap ℝ Q (1 / 2) = 1 := half_eq
  have h14 : algebraMap ℝ Q (1 / 4) = algebraMap ℝ Q (1 / 2) ^ 2 := by rw [← map_pow]; norm_num
  have v2 := mix_v hh h1 h2 h3 h4 hR hz hw
  have v3 := mix_v (z₃ := z₄) (z₄ := z₃) (w₃ := w₄) (w₄ := w₃) hh h1 h2 h4 h3 hR (by linear_combination hz) (by linear_combination hw)
  have hk' : Kap (algebraMap ℝ Q r) z₁ z₂ z₄ z₃ w₁ w₂ w₄ w₃ = Kap (algebraMap ℝ Q r) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ := by unfold Kap; ring
  rw [hk'] at v3
  have hs := mix_sum h1 h2 hz hw
  have hτ := mix_kap h1 h2 h3 h4 hR hz hw
  have hprod : (z₁ * w₃ + w₁ * z₃) * (z₁ * w₄ + w₁ * z₄) = (z₁ + z₂) * (w₁ + w₂) * algebraMap ℝ Q (1 + r) - algebraMap ℝ Q (4 * r) + Kap (algebraMap ℝ Q r) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ := by
    rw [Kap, map_add, map_one, map_mul, map_ofNat]; ring
  have hX : ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ m / 2) * RemM (algebraMap ℝ Q (1 / r)) (algebraMap ℝ Q (1 / 2)) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m
      = ∑ m ∈ Finset.range M, algebraMap ℝ Q (-(2 * e m)) * (aeval (1 - algebraMap ℝ Q (1 / 2) * algebraMap ℝ Q (1 / r) * Kap (algebraMap ℝ Q r) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄) (Chebyshev.T ℝ m) - 1) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [remM_eq hh h1 h2 h3 h4 hR hz hw]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [hκ m hm, show -2 * e m / 2 = -(2 * e m) * (1 / 2) by ring, map_mul]
      linear_combination (algebraMap ℝ Q (-(2 * e m)) * (aeval (1 - algebraMap ℝ Q (1 / 2) * algebraMap ℝ Q (1 / r) * Kap (algebraMap ℝ Q r) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄) (Chebyshev.T ℝ m) - 1)) * hh
  have hY : aeval ((z₁ + z₂) * (w₁ + w₂)) p * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ m / 2) * RemM (algebraMap ℝ Q (1 / r)) (algebraMap ℝ Q (1 / 2)) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m
      = ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ m / 2) * RemM (algebraMap ℝ Q (1 / r)) (algebraMap ℝ Q (1 / 2)) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m := by
    refine p_kill hp ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [mul_left_comm, remM_tau h1 h2 h3 h4 hR hz hw hh, mul_zero]
  rw [hY, hX, map_sub, aeval_mirror]
  generalize hD : De.comp (X ^ 2) + X * Do.comp (X ^ 2) = D at *
  generalize hδ : δe.comp (X ^ 2) + X * δo.comp (X ^ 2) = δ at *
  generalize hK : Kap (algebraMap ℝ Q r) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ = K at *
  have a1 := Ls_eq (z₁ * w₃ + w₁ * z₃) (z₁ * w₄ + w₁ * z₄) D
  have a2 := Ls_eq (z₁ * w₃ + w₁ * z₃) (z₁ * w₄ + w₁ * z₄) δ
  rw [hs, hprod] at a1 a2
  rw [Ls_split hτ] at a1
  have a3 := Ls_kill (a := algebraMap ℝ Q (1 + r)) (b := algebraMap ℝ Q (4 * r)) hτ δ
  rw [a2] at a3
  have b0 : K - algebraMap ℝ Q (4 * r) = -(algebraMap ℝ Q (4 * r) - K) := by ring
  have b1 : Ls 0 (K - algebraMap ℝ Q (4 * r)) D = 2 * aeval (algebraMap ℝ Q (4 * r) - K) De := by
    rw [b0, ← hD, map_add, Ls_even, Ls_odd, add_zero]
  have b2 : Ls 0 (-algebraMap ℝ Q (4 * r)) D = 2 * aeval (algebraMap ℝ Q (4 * r)) De := by
    rw [← hD, map_add, Ls_even, Ls_odd, add_zero]
  have b3 : Ls 0 (K - algebraMap ℝ Q (4 * r)) δ = 2 * aeval (algebraMap ℝ Q (4 * r) - K) δe := by
    rw [b0, ← hδ, map_add, Ls_even, Ls_odd, add_zero]
  rw [b1, b2] at a1
  rw [b3] at a3
  have c1 := congrArg (aeval (algebraMap ℝ Q (4 * r) - K)) hE
  have c2 := congrArg (aeval (algebraMap ℝ Q (4 * r))) hE
  have hrr : algebraMap ℝ Q (1 / (2 * r)) * algebraMap ℝ Q (4 * r) = 2 := by
    rw [← map_mul, ← map_ofNat (algebraMap ℝ Q) 2]; congr 1; field_simp; norm_num
  have hrs : algebraMap ℝ Q (1 / (2 * r)) = algebraMap ℝ Q (1 / 2) * algebraMap ℝ Q (1 / r) := by
    rw [← map_mul]; congr 1; field_simp
  have h4r : algebraMap ℝ Q (4 * r) = 4 * algebraMap ℝ Q r := by rw [map_mul, map_ofNat]
  simp only [map_sum, map_mul, map_add, map_sub, map_one, aeval_C, aeval_comp, aeval_X, map_ofNat] at c1 c2
  have g1 : algebraMap ℝ Q (1 / (2 * r)) * (4 * algebraMap ℝ Q r - K) - 1 = 1 - algebraMap ℝ Q (1 / 2) * algebraMap ℝ Q (1 / r) * K := by
    rw [mul_sub, ← h4r, hrr, hrs]; ring
  have g2 : algebraMap ℝ Q (1 / (2 * r)) * (4 * algebraMap ℝ Q r) - 1 = 1 := by rw [← h4r, hrr]; ring
  have g3 : ∀ m : ℕ, aeval (1 : Q) (Chebyshev.T ℝ m) = 1 := by
    intro m
    have := cheb_eval (x := (1 : Q)) (ξ := 1) (η := 1) (by ring) (by ring) m
    linear_combination algebraMap ℝ Q (1 / 2) * this - (aeval (1 : Q) (Chebyshev.T ℝ m) - 1) * hh + algebraMap ℝ Q (1 / 2) * (one_pow m : (1 : Q) ^ m = 1) * 2
  rw [g1] at c1
  rw [g2] at c2
  simp only [g3, mul_one] at c2
  have g4 : ∑ m ∈ Finset.range M, algebraMap ℝ Q (-(2 * e m)) * (aeval (1 - algebraMap ℝ Q (1 / 2) * algebraMap ℝ Q (1 / r) * K) (Chebyshev.T ℝ m) - 1)
      = -2 * ∑ m ∈ Finset.range M, algebraMap ℝ Q (e m) * aeval (1 - algebraMap ℝ Q (1 / 2) * algebraMap ℝ Q (1 / r) * K) (Chebyshev.T ℝ m)
        + 2 * ∑ m ∈ Finset.range M, algebraMap ℝ Q (e m) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_neg, map_mul, map_ofNat]; ring
  rw [g4, c1, c2]
  rw [h4r] at a1 a3 ⊢
  generalize algebraMap ℝ Q (1 + r) = R₁ at *
  simp only [map_mul, map_add, map_sub, map_ofNat, map_pow, aeval_C, aeval_X, h14]
  linear_combination (-1 : Q) * a1 + (aeval (z₁ * w₃ + w₁ * z₃) δ) * v2 + (aeval (z₁ * w₄ + w₁ * z₄) δ) * v3 + algebraMap ℝ Q (1 / 2) * a3
    + (aeval (z₁ * w₃ + w₁ * z₃) D + aeval (z₁ * w₄ + w₁ * z₄) D + (algebraMap ℝ Q r - algebraMap ℝ Q (1 / 2) ^ 2 * (z₁ * w₃ + w₁ * z₃) ^ 2) * aeval (z₁ * w₃ + w₁ * z₃) δ
      + (algebraMap ℝ Q r - algebraMap ℝ Q (1 / 2) ^ 2 * (z₁ * w₄ + w₁ * z₄) ^ 2) * aeval (z₁ * w₄ + w₁ * z₄) δ
      + 4 * algebraMap ℝ Q r * (2 * algebraMap ℝ Q (1 / 2) + 1) * (aeval (4 * algebraMap ℝ Q r - K) δe - aeval (4 * algebraMap ℝ Q r) δe)
      - 2 * algebraMap ℝ Q (1 / 2) * K * aeval (4 * algebraMap ℝ Q r - K) δe) * hh

lemma rem_scale (S h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q) (m : ℕ) :
    Rem h z₁ z₂ z₃ z₄ (S * w₁) (S * w₂) (S * w₃) (S * w₄) m = RemM (S ^ 2) h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m := by
  unfold Rem RemM
  rw [show h * (z₁ - z₂) * (h * (S * w₃ - S * w₄)) = h * (z₁ - z₂) * (h * (w₃ - w₄)) * S by ring,
    show h * (S * w₁ - S * w₂) * (h * (z₃ - z₄)) = h * (w₁ - w₂) * (h * (z₃ - z₄)) * S by ring,
    show h * (z₁ - z₂) * (h * (S * w₁ - S * w₂)) * (h * (z₃ - z₄) * (h * (S * w₃ - S * w₄)))
      = h * (z₁ - z₂) * (h * (w₁ - w₂)) * (h * (z₃ - z₄) * (h * (w₃ - w₄))) * S ^ 2 by ring,
    mul_pow _ S (2 * m), mul_pow _ S (2 * m), mul_pow _ (S ^ 2) m, pow_mul S 2 m]

/-- **four vectors of the same length** -/
theorem equal_identity (hr : 0 < r) (h1 : z₁ * w₁ = algebraMap ℝ Q r) (h2 : z₂ * w₂ = algebraMap ℝ Q r) (h3 : z₃ * w₃ = algebraMap ℝ Q r) (h4 : z₄ * w₄ = algebraMap ℝ Q r)
    (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0)
    {g p : ℝ[X]} {M : ℕ} {e o κ : ℕ → ℝ} (hκ : ∀ m, m ≠ 0 → κ m = -2 * e m) (hp : p.eval 0 = 1)
    (hg : g = ∑ m ∈ Finset.range M, (C (e m) * (Chebyshev.T ℝ (2 * m : ℕ)).comp (C (1 / (2 * r)) * X - 1)
      + C (o m) * (Chebyshev.T ℝ (2 * m + 1 : ℕ)).comp (C (1 / (2 * r)) * X - 1))) :
    aeval ((z₁ + z₂) * (w₁ + w₂)) g + aeval ((z₁ + z₃) * (w₁ + w₃)) g + aeval ((z₁ + z₄) * (w₁ + w₄)) g
      + aeval ((z₁ + z₂) * (w₁ + w₂)) p * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ m / 2) * RemM (algebraMap ℝ Q (1 / r) ^ 2) (algebraMap ℝ Q (1 / 2)) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m
      + aeval ((z₁ + z₃) * (w₁ + w₃)) p * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ m / 2) * RemM (algebraMap ℝ Q (1 / r) ^ 2) (algebraMap ℝ Q (1 / 2)) z₁ z₃ z₂ z₄ w₁ w₃ w₂ w₄ m
      + aeval ((z₁ + z₄) * (w₁ + w₄)) p * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ m / 2) * RemM (algebraMap ℝ Q (1 / r) ^ 2) (algebraMap ℝ Q (1 / 2)) z₁ z₄ z₂ z₃ w₁ w₄ w₂ w₃ m
      = algebraMap ℝ Q (∑ m ∈ Finset.range M, (3 * e m - o m)) := by
  have hR : algebraMap ℝ Q r * algebraMap ℝ Q (1 / r) = 1 := by rw [← map_mul, mul_one_div_cancel hr.ne', map_one]
  have hh : 2 * algebraMap ℝ Q (1 / 2) = 1 := half_eq
  have hrs : algebraMap ℝ Q (1 / (2 * r)) = algebraMap ℝ Q (1 / 2) * algebraMap ℝ Q (1 / r) := by
    rw [← map_mul]; congr 1; field_simp
  generalize hS : algebraMap ℝ Q (1 / r) = S at *
  generalize hH : algebraMap ℝ Q (1 / 2) = h at *
  have k1 : z₁ * (S * w₁) = 1 := by linear_combination S * h1 + hR
  have k2 : z₂ * (S * w₂) = 1 := by linear_combination S * h2 + hR
  have k3 : z₃ * (S * w₃) = 1 := by linear_combination S * h3 + hR
  have k4 : z₄ * (S * w₄) = 1 := by linear_combination S * h4 + hR
  have hw' : S * w₁ + S * w₂ + S * w₃ + S * w₄ = 0 := by linear_combination S * hw
  have hY : ∀ {a b c d a' b' c' d' : Q}, (∀ m, (a + b) * (a' + b') * RemM (S ^ 2) h a b c d a' b' c' d' m = 0) →
      aeval ((a + b) * (a' + b')) p * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ m / 2) * RemM (S ^ 2) h a b c d a' b' c' d' m
        = ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ m / 2) * RemM (S ^ 2) h a b c d a' b' c' d' m := by
    intro a b c d a' b' c' d' H
    refine p_kill hp ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun m _ => by rw [mul_left_comm, H m, mul_zero]
  have t1 := fun m => tau_rem hh k1 k2 k3 k4 hz hw' m
  have t2 := fun m => tau_rem hh k1 k3 k2 k4 (by linear_combination hz) (by linear_combination hw') m
  have t3 := fun m => tau_rem hh k1 k4 k2 k3 (by linear_combination hz) (by linear_combination hw') m
  have E := fun m => cheb_even hh k1 k2 k3 k4 hz hw' m
  have O := fun m => cheb_odd hh k1 k2 k3 k4 hz hw' m
  simp only [rem_scale] at t1 t2 t3 E
  rw [hY fun m => by linear_combination algebraMap ℝ Q r * t1 m - ((z₁ + z₂) * (w₁ + w₂) * RemM (S ^ 2) h z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m) * hR,
    hY fun m => by linear_combination algebraMap ℝ Q r * t2 m - ((z₁ + z₃) * (w₁ + w₃) * RemM (S ^ 2) h z₁ z₃ z₂ z₄ w₁ w₃ w₂ w₄ m) * hR,
    hY fun m => by linear_combination algebraMap ℝ Q r * t3 m - ((z₁ + z₄) * (w₁ + w₄) * RemM (S ^ 2) h z₁ z₄ z₂ z₃ w₁ w₄ w₂ w₃ m) * hR]
  have x2 : h * S * ((z₁ + z₂) * (w₁ + w₂)) - 1 = h * (z₁ * (S * w₂) + S * w₁ * z₂) := by linear_combination h * k1 + h * k2 + hh
  have x3 : h * S * ((z₁ + z₃) * (w₁ + w₃)) - 1 = h * (z₁ * (S * w₃) + S * w₁ * z₃) := by linear_combination h * k1 + h * k3 + hh
  have x4 : h * S * ((z₁ + z₄) * (w₁ + w₄)) - 1 = h * (z₁ * (S * w₄) + S * w₁ * z₄) := by linear_combination h * k1 + h * k4 + hh
  rw [hg]
  simp only [map_sum, map_add, map_mul, aeval_C, aeval_comp, map_sub, aeval_X, map_one, hrs, x2, x3, x4]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : ∀ {a b c d a' b' c' d' : Q}, algebraMap ℝ Q (κ m / 2) * RemM (S ^ 2) h a b c d a' b' c' d' m = -(algebraMap ℝ Q (e m) * RemM (S ^ 2) h a b c d a' b' c' d' m) := by
    intro a b c d a' b' c' d'
    by_cases h0 : m = 0
    · subst h0; simp [RemM]; ring
    · rw [hκ m h0, show -2 * e m / 2 = -(e m) by ring, map_neg, neg_mul]
  rw [hm, hm, hm, map_ofNat]
  linear_combination algebraMap ℝ Q (e m) * E m + algebraMap ℝ Q (o m) * O m

/-! ### Three vectors of one length and one of the other -/

/-- power sums of the three roots of `X³ - E X² + e₂ X - e₃` -/
def Pt (E e₂ e₃ : Q) : ℕ → Q
  | 0 => 3
  | 1 => E
  | 2 => E ^ 2 - 2 * e₂
  | n + 3 => E * Pt E e₂ e₃ (n + 2) - e₂ * Pt E e₂ e₃ (n + 1) + e₃ * Pt E e₂ e₃ n

lemma Pt_eq (a b c : Q) (n : ℕ) : Pt (a + b + c) (a * b + a * c + b * c) (a * b * c) n = a ^ n + b ^ n + c ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Pt]; ring
    | 1 => simp [Pt]
    | 2 => simp [Pt]; ring
    | n + 3 => rw [Pt, ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]; ring

lemma aeval_Pt (E e₂ e₃ : ℝ[X]) (y : Q) (n : ℕ) : aeval y (Pt E e₂ e₃ n) = Pt (aeval y E) (aeval y e₂) (aeval y e₃) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp only [Pt, map_ofNat]
    | 1 => simp [Pt]
    | 2 => simp only [Pt, map_sub, map_mul, map_pow, map_ofNat]
    | n + 3 => simp only [Pt, map_sub, map_add, map_mul, ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]

/-- three vectors of squared length `r`, one of squared length `ρ`; the polynomial is given in the variable `y = τ/r - 2` -/
theorem three_identity {ρ : ℝ} (hr : 0 < r) (h1 : z₁ * w₁ = algebraMap ℝ Q r) (h2 : z₂ * w₂ = algebraMap ℝ Q r) (h3 : z₃ * w₃ = algebraMap ℝ Q r) (h4 : z₄ * w₄ = algebraMap ℝ Q ρ)
    (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) {F : ℝ[X]} {E T : ℝ} (hE : E = ρ / r - 3)
    (hF : F.sum (fun n c => C c * Pt (C E) X (C (E ^ 2 - 4) - 2 * X) n) = C T) :
    aeval ((z₁ + z₂) * (w₁ + w₂)) (F.comp (C (1 / r) * X - 2)) + aeval ((z₁ + z₃) * (w₁ + w₃)) (F.comp (C (1 / r) * X - 2))
      + aeval ((z₂ + z₃) * (w₂ + w₃)) (F.comp (C (1 / r) * X - 2)) = algebraMap ℝ Q T := by
  have hR : algebraMap ℝ Q r * algebraMap ℝ Q (1 / r) = 1 := by rw [← map_mul, mul_one_div_cancel hr.ne', map_one]
  have hEq : algebraMap ℝ Q E = algebraMap ℝ Q ρ * algebraMap ℝ Q (1 / r) - 3 := by
    rw [hE, ← map_ofNat (algebraMap ℝ Q) 3, ← map_mul, ← map_sub]; congr 1; field_simp
  have hE3 : algebraMap ℝ Q (E ^ 2 - 4) = algebraMap ℝ Q E ^ 2 - 4 := by
    rw [map_sub, map_pow, map_ofNat]
  generalize hS : algebraMap ℝ Q (1 / r) = S at *
  have k1 : z₁ * (S * w₁) = 1 := by linear_combination S * h1 + hR
  have k2 : z₂ * (S * w₂) = 1 := by linear_combination S * h2 + hR
  have k3 : z₃ * (S * w₃) = 1 := by linear_combination S * h3 + hR
  have x2 : S * ((z₁ + z₂) * (w₁ + w₂)) - 2 = z₁ * (S * w₂) + S * w₁ * z₂ := by linear_combination k1 + k2
  have x3 : S * ((z₁ + z₃) * (w₁ + w₃)) - 2 = z₁ * (S * w₃) + S * w₁ * z₃ := by linear_combination k1 + k3
  have x4 : S * ((z₂ + z₃) * (w₂ + w₃)) - 2 = z₂ * (S * w₃) + S * w₂ * z₃ := by linear_combination k2 + k3
  generalize hv1 : S * w₁ = v₁ at *
  generalize hv2 : S * w₂ = v₂ at *
  generalize hv3 : S * w₃ = v₃ at *
  have s1 : (z₁ * v₂ + v₁ * z₂) + (z₁ * v₃ + v₁ * z₃) + (z₂ * v₃ + v₂ * z₃) = algebraMap ℝ Q E := by
    rw [hEq]
    subst hv1 hv2 hv3
    linear_combination (-(S * w₄)) * hz + (S * (z₁ + z₂ + z₃)) * hw - k1 - k2 - k3 + S * h4
  have s3 : (z₁ * v₂ + v₁ * z₂) * (z₁ * v₃ + v₁ * z₃) * (z₂ * v₃ + v₂ * z₃)
      = algebraMap ℝ Q (E ^ 2 - 4) - 2 * ((z₁ * v₂ + v₁ * z₂) * (z₁ * v₃ + v₁ * z₃) + (z₁ * v₂ + v₁ * z₂) * (z₂ * v₃ + v₂ * z₃) + (z₁ * v₃ + v₁ * z₃) * (z₂ * v₃ + v₂ * z₃)) := by
    rw [hE3, ← s1]
    clear s1 hEq hE3 hF hE x2 x3 x4 h1 h2 h3 h4 hz hw hR hv1 hv2 hv3
    grind
  generalize z₁ * v₂ + v₁ * z₂ = A at *
  generalize z₁ * v₃ + v₁ * z₃ = B at *
  generalize z₂ * v₃ + v₂ * z₃ = D at *
  have key : ∀ n, aeval (A * B + A * D + B * D) (Pt (C E) X (C (E ^ 2 - 4) - 2 * X) n) = A ^ n + B ^ n + D ^ n := by
    intro n
    rw [← Pt_eq, aeval_Pt, s1, s3]; simp only [aeval_C, aeval_X, map_sub, map_mul, map_ofNat]
  have hF' := congrArg (aeval (A * B + A * D + B * D)) hF
  rw [aeval_C, Polynomial.sum, map_sum] at hF'
  simp only [aeval_comp, map_sub, map_mul, map_ofNat, aeval_C, aeval_X, hS, x2, x3, x4]
  rw [← hF', aeval_eq_sum_range, aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have e : F.support ⊆ Finset.range (F.natDegree + 1) := supp_subset_range (Nat.lt_succ_self _)
  rw [Finset.sum_subset e fun n _ hn => by rw [notMem_support_iff.1 hn]; simp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, key, aeval_C, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring
end main
end Cir
end Dodecagonal
