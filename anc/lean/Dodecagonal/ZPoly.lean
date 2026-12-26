import Mathlib

/-! # Polynomials over `ℤ[√3]` as lists, and a Bernstein positivity test for polynomial matrices -/

namespace Dodecagonal
namespace ZP
open Polynomial

/-- `a + b√3` -/
abbrev Z3 := ℤ × ℤ

/-- the real value -/
noncomputable def ev (a : Z3) : ℝ := a.1 + a.2 * √3

def zadd (a b : Z3) : Z3 := (Int.add a.1 b.1, Int.add a.2 b.2)
def zmul (a b : Z3) : Z3 := (Int.add (Int.mul a.1 b.1) (Int.mul 3 (Int.mul a.2 b.2)), Int.add (Int.mul a.1 b.2) (Int.mul a.2 b.1))
def zneg (a : Z3) : Z3 := (-a.1, -a.2)

lemma s3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
lemma ev_add (a b : Z3) : ev (zadd a b) = ev a + ev b := by
  simp only [ev, zadd, Int.add_def, Int.cast_add]; ring
lemma ev_mul (a b : Z3) : ev (zmul a b) = ev a * ev b := by
  simp only [ev, zmul, Int.add_def, Int.mul_def, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination (-(a.2 : ℝ) * b.2) * s3
lemma ev_neg (a : Z3) : ev (zneg a) = -ev a := by
  simp only [ev, zneg, Int.cast_neg]; ring
lemma ev_zero : ev (0, 0) = 0 := by simp [ev]
lemma ev_int (n : ℤ) : ev (n, 0) = n := by simp [ev]

/-- the test `0 < a + b√3` -/
def zpos (a : Z3) : Bool :=
  if 0 ≤ a.1 then (if 0 ≤ a.2 then decide (a.1 ≠ 0) || decide (a.2 ≠ 0) else decide (Int.mul 3 (Int.mul a.2 a.2) < Int.mul a.1 a.1))
  else (if 0 ≤ a.2 then decide (Int.mul a.1 a.1 < Int.mul 3 (Int.mul a.2 a.2)) else false)

lemma ev_pos {a : Z3} (h : zpos a = true) : 0 < ev a := by
  obtain ⟨x, y⟩ := a
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  simp only [zpos, Int.mul_def] at h
  simp only [ev]
  split_ifs at h with h1 h2 h2
  · have h1' : (0 : ℝ) ≤ x := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ y := by exact_mod_cast h2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have : (0 : ℝ) < x := lt_of_le_of_ne h1' (by exact_mod_cast h.symm)
      positivity
    · have : (0 : ℝ) < y := lt_of_le_of_ne h2' (by exact_mod_cast h.symm)
      positivity
  · have h1' : (0 : ℝ) ≤ x := by exact_mod_cast h1
    have h2' : (y : ℝ) < 0 := by exact_mod_cast not_le.1 h2
    have h' : (3 : ℝ) * (y * y) < x * x := by exact_mod_cast of_decide_eq_true h
    have h4 : (-y * √3) < x := by
      refine lt_of_pow_lt_pow_left₀ 2 h1' ?_
      calc (-y * √3) ^ 2 = y * y * (√3 * √3) := by ring
        _ = 3 * (y * y) := by rw [s3]; ring
        _ < x ^ 2 := by rw [pow_two]; exact h'
    linarith
  · have h1' : (x : ℝ) < 0 := by exact_mod_cast not_le.1 h1
    have h2' : (0 : ℝ) ≤ y := by exact_mod_cast h2
    have h' : (x * x : ℝ) < 3 * (y * y) := by exact_mod_cast of_decide_eq_true h
    have h4 : (-x : ℝ) < y * √3 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      calc (-x : ℝ) ^ 2 = x * x := by ring
        _ < 3 * (y * y) := h'
        _ = y * y * (√3 * √3) := by rw [s3]; ring
        _ = (y * √3) ^ 2 := by ring
    linarith

/-- the test `0 ≤ a + b√3` -/
def znn (a : Z3) : Bool := (decide (a.1 = 0) && decide (a.2 = 0)) || zpos a
lemma ev_nn {a : Z3} (h : znn a = true) : 0 ≤ ev a := by
  simp only [znn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · simp [ev, h.1, h.2]
  · exact (ev_pos h).le

/-! ### Lists as polynomials -/

/-- the polynomial of a coefficient list -/
noncomputable def P : List Z3 → ℝ[X]
  | [] => 0
  | a :: l => C (ev a) + X * P l

def padd : List Z3 → List Z3 → List Z3
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => zadd a b :: padd p q
def psmul (c : Z3) : List Z3 → List Z3
  | [] => []
  | a :: p => zmul c a :: psmul c p
/-- `(c + h X) p`, with the carry `h * prev` -/
def lgo (c h : Z3) : Z3 → List Z3 → List Z3
  | b, [] => [b]
  | b, a :: p => zadd (zmul c a) b :: lgo c h (zmul h a) p
def lmul (c h : Z3) (p : List Z3) : List Z3 := lgo c h (0, 0) p
/-- `p (c + h X)` -/
def pcomp (c h : Z3) : List Z3 → List Z3
  | [] => []
  | a :: p => padd [a] (lmul c h (pcomp c h p))
def pmul : List Z3 → List Z3 → List Z3
  | [], _ => []
  | a :: p, q => padd (psmul a q) ((0, 0) :: pmul p q)
def pzero : List Z3 → Bool
  | [] => true
  | a :: p => decide (a.1 = 0) && decide (a.2 = 0) && pzero p
def peq (p q : List Z3) : Bool := pzero (padd p (psmul (-1, 0) q))

lemma P_nil : P [] = 0 := rfl
lemma P_cons (a : Z3) (l : List Z3) : P (a :: l) = C (ev a) + X * P l := rfl
lemma P_add : ∀ p q : List Z3, P (padd p q) = P p + P q
  | [], q => by simp [padd, P]
  | a :: p, [] => by simp [padd, P]
  | a :: p, b :: q => by simp only [padd, P, P_add p q, ev_add, map_add]; ring
lemma P_smul (c : Z3) : ∀ p : List Z3, P (psmul c p) = C (ev c) * P p
  | [] => by simp [psmul, P]
  | a :: p => by simp only [psmul, P, P_smul c p, ev_mul, map_mul]; ring
lemma P_lgo (c h : Z3) : ∀ (p : List Z3) (b : Z3), P (lgo c h b p) = C (ev b) + (C (ev c) + C (ev h) * X) * P p
  | [], b => by simp [lgo, P]
  | a :: p, b => by simp only [lgo, P, P_lgo c h p, ev_mul, ev_add, map_mul, map_add]; ring
lemma P_lmul (c h : Z3) (p : List Z3) : P (lmul c h p) = (C (ev c) + C (ev h) * X) * P p := by
  rw [lmul, P_lgo, ev_zero, map_zero, zero_add]
lemma P_comp (c h : Z3) : ∀ p : List Z3, P (pcomp c h p) = (P p).comp (C (ev c) + C (ev h) * X)
  | [] => by simp [pcomp, P]
  | a :: p => by
    rw [pcomp, P_add, P_lmul, P_comp c h p]; simp [P]
lemma P_mul : ∀ p q : List Z3, P (pmul p q) = P p * P q
  | [], q => by simp [pmul, P]
  | a :: p, q => by simp only [pmul, P_add, P_smul, P, P_mul p q, ev_zero, map_zero]; ring
lemma P_zero : ∀ p : List Z3, pzero p = true → P p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [pzero, Bool.and_eq_true, decide_eq_true_eq] at h
    have : ev a = 0 := by simp [ev, h.1.1, h.1.2]
    rw [P, P_zero p h.2, this]; simp
lemma P_eq {p q : List Z3} (h : peq p q = true) : P p = P q := by
  have := P_zero _ h
  rw [P_add, P_smul, ev_int] at this
  push_cast at this
  rw [map_neg, map_one] at this
  linear_combination this

/-- evaluation -/
noncomputable def pv (p : List Z3) (x : ℝ) : ℝ := (P p).eval x
lemma pv_nil (x : ℝ) : pv [] x = 0 := by simp [pv, P]
lemma pv_cons (a : Z3) (p : List Z3) (x : ℝ) : pv (a :: p) x = ev a + x * pv p x := by simp [pv, P]
lemma pv_add (p q : List Z3) (x : ℝ) : pv (padd p q) x = pv p x + pv q x := by simp [pv, P_add]
lemma pv_smul (c : Z3) (p : List Z3) (x : ℝ) : pv (psmul c p) x = ev c * pv p x := by simp [pv, P_smul]
lemma pv_mul (p q : List Z3) (x : ℝ) : pv (pmul p q) x = pv p x * pv q x := by simp [pv, P_mul]

/-! ### Bernstein coefficients -/

/-- `∑ C_j β^j α^(n-j)` for a list of length `n+1` -/
noncomputable def hv (α β : ℝ) : List Z3 → ℝ
  | [] => 0
  | a :: p => ev a * α ^ p.length + β * hv α β p

/-- integer version of `lgo` -/
def igo (c h : ℤ) : Z3 → List Z3 → List Z3
  | b, [] => [b]
  | b, a :: p => (Int.add (Int.mul c a.1) b.1, Int.add (Int.mul c a.2) b.2) :: igo c h (Int.mul h a.1, Int.mul h a.2) p
lemma igo_length (c h : ℤ) : ∀ (p : List Z3) (b : Z3), (igo c h b p).length = p.length + 1
  | [], _ => rfl
  | a :: p, b => by rw [igo, List.length_cons, igo_length c h p, List.length_cons]
lemma hv_igo (α β : ℝ) (c h : ℤ) : ∀ (p : List Z3) (b : Z3), hv α β (igo c h b p) = ev b * α ^ p.length + (c * α + h * β) * hv α β p
  | [], b => by simp [igo, hv]
  | a :: p, b => by
    simp only [igo, hv, hv_igo α β c h p, igo_length, List.length_cons, ev, Int.add_def, Int.mul_def, Int.cast_add, Int.cast_mul]
    ring

lemma padd_length : ∀ p q : List Z3, p.length = q.length → (padd p q).length = q.length
  | [], q, _ => rfl
  | a :: p, [], h => by simp at h
  | a :: p, b :: q, h => by rw [padd, List.length_cons, padd_length p q (by simpa using h), List.length_cons]
lemma hv_add (α β : ℝ) : ∀ p q : List Z3, p.length = q.length → hv α β (padd p q) = hv α β p + hv α β q
  | [], q, h => by simp [padd, hv]
  | a :: p, [], h => by simp at h
  | a :: p, b :: q, h => by
    have h' : p.length = q.length := by simpa using h
    simp only [padd, hv, hv_add α β p q h', padd_length p q h', h', ev_add]; ring
lemma psmul_length (c : Z3) : ∀ p : List Z3, (psmul c p).length = p.length
  | [] => rfl
  | a :: p => by rw [psmul, List.length_cons, psmul_length c p, List.length_cons]
lemma hv_smul (α β : ℝ) (c : Z3) : ∀ p : List Z3, hv α β (psmul c p) = ev c * hv α β p
  | [] => by simp [psmul, hv]
  | a :: p => by simp only [psmul, hv, hv_smul α β c p, psmul_length, ev_mul]; ring

/-- the coefficients of `∑ p_i (l α + u β)^i (m α + m β)^(d-i)`, together with those of `(m α + m β)^(d+1)` -/
def bgo (l u m : ℤ) : List Z3 → List Z3 × List Z3
  | [] => ([(1, 0)], [])
  | a :: p => match bgo l u m p with
    | (R, H) => (igo m m (0, 0) R, padd (psmul a R) (igo l u (0, 0) H))
def bern (l u m : ℤ) (p : List Z3) : List Z3 := (bgo l u m p).2

lemma bgo_spec (l u m : ℤ) (α β τ : ℝ) (h : (l : ℝ) * α + u * β = τ * (m * α + m * β)) : ∀ p : List Z3,
    (bgo l u m p).1.length = p.length + 1 ∧ (bgo l u m p).2.length = p.length ∧ hv α β (bgo l u m p).1 = (m * α + m * β) ^ p.length
      ∧ (m * α + m * β) * hv α β (bgo l u m p).2 = (m * α + m * β) ^ p.length * pv p τ
  | [] => by simp [bgo, hv, ev, pv, P]
  | a :: p => by
    obtain ⟨h1, h2, h3, h4⟩ := bgo_spec l u m α β τ h p
    have e : bgo l u m (a :: p) = (igo m m (0, 0) (bgo l u m p).1, padd (psmul a (bgo l u m p).1) (igo l u (0, 0) (bgo l u m p).2)) := rfl
    have hl : (psmul a (bgo l u m p).1).length = (igo l u (0, 0) (bgo l u m p).2).length := by rw [psmul_length, igo_length, h1, h2]
    rw [e]
    refine ⟨by simp only [igo_length, h1, List.length_cons], ?_, ?_, ?_⟩
    · simp only [padd_length _ _ hl, igo_length, h2, List.length_cons]
    · simp only [hv_igo, ev_zero, zero_mul, zero_add, h3, List.length_cons]; ring
    · simp only [hv_add α β _ _ hl, hv_smul, hv_igo, ev_zero, zero_mul, zero_add, h3, List.length_cons, h, pv_cons]
      linear_combination (τ * (m * α + m * β)) * h4

/-- the value at a point of the interval, in terms of the Bernstein coefficients -/
lemma bern_eq (l u m : ℤ) {τ : ℝ} (p : List Z3) :
    ((u : ℝ) - l) * (m * ((u : ℝ) - l)) ^ p.length * pv p τ * m = (u - l) * m * (m * (u - l)) * hv (u - m * τ) (m * τ - l) (bern l u m p) := by
  have h : (l : ℝ) * (u - m * τ) + u * (m * τ - l) = τ * (m * (u - m * τ) + m * (m * τ - l)) := by ring
  have h4 := (bgo_spec l u m (u - m * τ) (m * τ - l) τ h p).2.2.2
  have e : (m : ℝ) * (u - m * τ) + m * (m * τ - l) = m * (u - l) := by ring
  rw [e] at h4
  rw [bern]
  linear_combination (-((u : ℝ) - l) * m) * h4

lemma bern_length (l u m : ℤ) (p : List Z3) : (bern l u m p).length = p.length :=
  (bgo_spec l u m 0 0 0 (by simp) p).2.1

/-! ### Scalar test -/

def allnn : List Z3 → Bool
  | [] => true
  | a :: p => znn a && allnn p
lemma hv_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : ∀ p : List Z3, allnn p = true → 0 ≤ hv α β p
  | [], _ => le_rfl
  | a :: p, h => by
    simp only [allnn, Bool.and_eq_true] at h
    exact add_nonneg (mul_nonneg (ev_nn h.1) (pow_nonneg hα _)) (mul_nonneg hβ (hv_nonneg hα hβ p h.2))

/-- `p ≥ 0` on `[l/m, u/m]` -/
def scal (l u m : ℤ) (p : List Z3) : Bool := decide (0 < m) && decide (l < u) && allnn (bern l u m p)

lemma le_of_bern {l u m : ℤ} (hm : 0 < m) (hlu : l < u) {τ v : ℝ} {n : ℕ} {X : ℝ}
    (e : ((u : ℝ) - l) * (m * ((u : ℝ) - l)) ^ n * v * m = (u - l) * m * (m * (u - l)) * X) (hX : 0 ≤ X) : 0 ≤ v := by
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (0 : ℝ) < (u : ℝ) - l := by rw [sub_pos]; exact_mod_cast hlu
  by_contra h
  rw [not_le] at h
  have h3 : ((u : ℝ) - l) * (m * ((u : ℝ) - l)) ^ n * v * m < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h) h1
  rw [e] at h3
  exact absurd h3 (not_lt.2 (by positivity))

theorem scal_sound {l u m : ℤ} {p : List Z3} (h : scal l u m p = true) {τ : ℝ} (h1 : (l : ℝ) ≤ m * τ) (h2 : m * τ ≤ u) : 0 ≤ pv p τ := by
  simp only [scal, Bool.and_eq_true, decide_eq_true_eq] at h
  exact le_of_bern (τ := τ) h.1.1 h.1.2 (bern_eq l u m p) (hv_nonneg (by linarith) (by linarith) _ h.2)

/-! ### Matrix test -/

/-- strict positivity of the leading minors of `[[a,d,e],[d,b,f],[e,f,c]]` -/
def pd3 (a b c d e f : Z3) : Bool :=
  zpos a &&
  (match zadd (zmul a b) (zneg (zmul d d)) with
   | m2 => zpos m2 &&
     zpos (zadd (zmul c m2) (zadd (zneg (zmul f (zadd (zmul a f) (zneg (zmul d e))))) (zmul e (zadd (zmul d f) (zneg (zmul b e)))))))

lemma pd3_sound {a b c d e f : Z3} (h : pd3 a b c d e f = true) (x y z : ℝ) :
    0 ≤ ev a * x ^ 2 + ev b * y ^ 2 + ev c * z ^ 2 + 2 * ev d * (x * y) + 2 * ev e * (x * z) + 2 * ev f * (y * z) := by
  simp only [pd3, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := ev_pos h1
  have h2 := ev_pos h2
  have h3 := ev_pos h3
  simp only [ev_add, ev_mul, ev_neg] at h2 h3
  generalize ev a = A at *
  generalize ev b = B at *
  generalize ev c = C at *
  generalize ev d = D at *
  generalize ev e = E at *
  generalize ev f = F at *
  have e1 : A * (A * B + -(D * D)) * (A * x ^ 2 + B * y ^ 2 + C * z ^ 2 + 2 * D * (x * y) + 2 * E * (x * z) + 2 * F * (y * z))
      = (A * B + -(D * D)) * (A * x + D * y + E * z) ^ 2 + ((A * B + -(D * D)) * y + (A * F - D * E) * z) ^ 2
        + A * (C * (A * B + -(D * D)) + (-(F * (A * F + -(D * E))) + E * (D * F + -(B * E)))) * z ^ 2 := by ring
  by_contra hn
  rw [not_le] at hn
  have h4 := mul_neg_of_pos_of_neg (mul_pos h1 h2) hn
  rw [e1] at h4
  exact absurd h4 (not_lt.2 (by positivity))

def all3 : List Z3 → List Z3 → List Z3 → List Z3 → List Z3 → List Z3 → Bool
  | [], [], [], [], [], [] => true
  | a :: A, b :: B, c :: C, d :: D, e :: E, f :: F => pd3 a b c d e f && all3 A B C D E F
  | _, _, _, _, _, _ => false

lemma all3_sound {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x y z : ℝ) : ∀ A B C D E F : List Z3, all3 A B C D E F = true →
    0 ≤ hv α β A * x ^ 2 + hv α β B * y ^ 2 + hv α β C * z ^ 2 + 2 * hv α β D * (x * y) + 2 * hv α β E * (x * z) + 2 * hv α β F * (y * z)
      ∧ A.length = F.length ∧ B.length = F.length ∧ C.length = F.length ∧ D.length = F.length ∧ E.length = F.length
  | [], [], [], [], [], [], _ => by simp [hv]
  | a :: A, b :: B, c :: C, d :: D, e :: E, f :: F, h => by
    simp only [all3, Bool.and_eq_true] at h
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := all3_sound hα hβ x y z A B C D E F h.2
    refine ⟨?_, by simp [i2], by simp [i3], by simp [i4], by simp [i5], by simp [i6]⟩
    simp only [hv, i2, i3, i4, i5, i6]
    have j1 := mul_nonneg (pow_nonneg hα F.length) (pd3_sound h.1 x y z)
    have j2 := mul_nonneg hβ i1
    linarith
  | [], [], [], [], [], _ :: _, h => by simp [all3] at h
  | [], [], [], [], _ :: _, _, h => by simp [all3] at h
  | [], [], [], _ :: _, _, _, h => by simp [all3] at h
  | [], [], _ :: _, _, _, _, h => by simp [all3] at h
  | [], _ :: _, _, _, _, _, h => by simp [all3] at h
  | _ :: _, [], _, _, _, _, h => by simp [all3] at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp [all3] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => by simp [all3] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, h => by simp [all3] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], h => by simp [all3] at h

/-- positive definiteness of the matrix polynomial on `[l/m, u/m]` -/
def mat3 (l u m : ℤ) (A B C D E F : List Z3) : Bool :=
  decide (0 < m) && decide (l < u) && all3 (bern l u m A) (bern l u m B) (bern l u m C) (bern l u m D) (bern l u m E) (bern l u m F)

theorem mat3_sound {l u m : ℤ} {A B C D E F : List Z3} (h : mat3 l u m A B C D E F = true) {τ : ℝ} (h1 : (l : ℝ) ≤ m * τ) (h2 : m * τ ≤ u) (x y z : ℝ) :
    0 ≤ pv A τ * x ^ 2 + pv B τ * y ^ 2 + pv C τ * z ^ 2 + 2 * pv D τ * (x * y) + 2 * pv E τ * (x * z) + 2 * pv F τ * (y * z) := by
  simp only [mat3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := all3_sound (α := u - m * τ) (β := m * τ - l) (by linarith) (by linarith) x y z _ _ _ _ _ _ h.2
  simp only [bern_length] at i2 i3 i4 i5 i6
  refine le_of_bern (τ := τ) (n := F.length) h.1.1 h.1.2 ?_ i1
  have a1 := bern_eq l u m (τ := τ) A
  have a2 := bern_eq l u m (τ := τ) B
  have a3 := bern_eq l u m (τ := τ) C
  have a4 := bern_eq l u m (τ := τ) D
  have a5 := bern_eq l u m (τ := τ) E
  have a6 := bern_eq l u m (τ := τ) F
  rw [i2] at a1; rw [i3] at a2; rw [i4] at a3; rw [i5] at a4; rw [i6] at a5
  linear_combination x ^ 2 * a1 + y ^ 2 * a2 + z ^ 2 * a3 + 2 * (x * y) * a4 + 2 * (x * z) * a5 + 2 * (y * z) * a6

end ZP
end Dodecagonal
