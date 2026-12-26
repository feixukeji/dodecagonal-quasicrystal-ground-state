import Dodecagonal.OneStarThm

/-! # Lemma 9.6: the algebra

In a commutative ring with two derivations, let `U_d`, `d ∈ D`, satisfy the relations of a character of `ℤ[ζ]` and the equations
`Z W U_d = |d|² U_d`. Then every monomial of total frequency `s` satisfies `Z W χ = |s|² χ`. -/

namespace Dodecagonal
open OneStar

/-- the relations of a character -/
structure ChRel {R : Type*} [CommRing R] (U : Fin 24 → R) : Prop where
  one : ∀ i, U i * U (negI i) = 1
  r4 : U 4 = U 2 * U 6
  r5 : U 5 = U 3 * U 7
  r12 : U 12 = U 0 * U 1
  r13 : U 13 = U 1 * U 2
  r14 : U 14 = U 2 * U 3
  r15 : U 15 = U 3 * U 4
  r16 : U 16 = U 4 * U 5
  r17 : U 17 = U 5 * U 6

namespace ChRel
variable {R : Type*} [CommRing R] {U : Fin 24 → R} (h : ChRel U)

/-- the values as units -/
def un (i : Fin 24) : Rˣ := ⟨U i, U (negI i), h.one i, by rw [mul_comm]; exact h.one i⟩

/-- the character -/
def ch (v : IV) : Rˣ := h.un 0 ^ v.1 * h.un 1 ^ v.2.1 * h.un 2 ^ v.2.2.1 * h.un 3 ^ v.2.2.2

lemma ch_add (u v : IV) : h.ch (u + v) = h.ch u * h.ch v := by
  simp only [ch, Prod.fst_add, Prod.snd_add, zpow_add]
  simp only [mul_assoc, mul_left_comm, mul_comm]
lemma ch_zero : h.ch 0 = 1 := by simp [ch]
lemma ch_neg (u : IV) : h.ch (-u) = (h.ch u)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ch_add, neg_add_cancel, ch_zero]

lemma un_neg (i : Fin 24) : h.un (negI i) = (h.un i)⁻¹ := by
  ext; change U (negI i) = U (negI i); rfl

lemma ch_D (i : Fin 24) : h.ch (Dvec i) = h.un i := by
  have b0 : h.ch (Dvec 0) = h.un 0 := by simp [ch, show Dvec 0 = (1, 0, 0, 0) by decide]
  have b1 : h.ch (Dvec 1) = h.un 1 := by simp [ch, show Dvec 1 = (0, 1, 0, 0) by decide]
  have b2 : h.ch (Dvec 2) = h.un 2 := by simp [ch, show Dvec 2 = (0, 0, 1, 0) by decide]
  have b3 : h.ch (Dvec 3) = h.un 3 := by simp [ch, show Dvec 3 = (0, 0, 0, 1) by decide]
  have ng : ∀ i j : Fin 24, negI i = j → h.ch (Dvec i) = h.un i → h.ch (Dvec j) = h.un j := by
    rintro i _ rfl hi; rw [Dvec_negI, ch_neg, hi, un_neg]
  have pr : ∀ i j k : Fin 24, Dvec i = Dvec j + Dvec k → U i = U j * U k → h.ch (Dvec j) = h.un j → h.ch (Dvec k) = h.un k → h.ch (Dvec i) = h.un i := by
    intro i j k h1 h2 h3 h4
    rw [h1, ch_add, h3, h4]; ext; exact h2.symm
  have b6 := ng 0 6 (by decide) b0
  have b7 := ng 1 7 (by decide) b1
  have b8 := ng 2 8 (by decide) b2
  have b9 := ng 3 9 (by decide) b3
  have b4 := pr 4 2 6 (by decide) h.r4 b2 b6
  have b5 := pr 5 3 7 (by decide) h.r5 b3 b7
  have b10 := ng 4 10 (by decide) b4
  have b11 := ng 5 11 (by decide) b5
  have b12 := pr 12 0 1 (by decide) h.r12 b0 b1
  have b13 := pr 13 1 2 (by decide) h.r13 b1 b2
  have b14 := pr 14 2 3 (by decide) h.r14 b2 b3
  have b15 := pr 15 3 4 (by decide) h.r15 b3 b4
  have b16 := pr 16 4 5 (by decide) h.r16 b4 b5
  have b17 := pr 17 5 6 (by decide) h.r17 b5 b6
  have b18 := ng 12 18 (by decide) b12
  have b19 := ng 13 19 (by decide) b13
  have b20 := ng 14 20 (by decide) b14
  have b21 := ng 15 21 (by decide) b15
  have b22 := ng 16 22 (by decide) b16
  have b23 := ng 17 23 (by decide) b17
  fin_cases i <;> assumption

/-- products of the `U_d` are values of the character -/
lemma prod_eq {n : ℕ} (d : Fin n → Fin 24) : ∏ j, U (d j) = (h.ch (∑ j, Dvec (d j)) : R) := by
  induction n with
  | zero => simp [ch_zero]
  | succ n ih => rw [Fin.prod_univ_castSucc, ih, Fin.sum_univ_castSucc, ch_add, ch_D]; rfl
end ChRel

/-- two derivations, and the wave equations -/
structure ChLap {R : Type*} [CommRing R] [Algebra ℂ R] (Z W : R → R) (U : Fin 24 → R) : Prop where
  Z_add : ∀ x y, Z (x + y) = Z x + Z y
  Z_mul : ∀ x y, Z (x * y) = x * Z y + y * Z x
  W_mul : ∀ x y, W (x * y) = x * W y + y * W x
  lap : ∀ i, Z (W (U i)) = algebraMap ℂ R ((‖Dc i‖ ^ 2 : ℝ) : ℂ) * U i

section
variable {R : Type*} [CommRing R] [Algebra ℂ R] {Z W : R → R} {U : Fin 24 → R}

/-- the logarithmic derivative of the character -/
def ChRel.ld (h : ChRel U) (D : R → R) (hD : ∀ x y, D (x * y) = x * D y + y * D x) : IV →+ R :=
  AddMonoidHom.mk' (fun v => ((h.ch v)⁻¹ : Rˣ) * D (h.ch v)) fun u v => by
    simp only [h.ch_add, Units.val_mul, hD, mul_inv]
    have h1 : ((h.ch u)⁻¹ : Rˣ) * (h.ch u : R) = 1 := Units.inv_mul _
    have h2 : ((h.ch v)⁻¹ : Rˣ) * (h.ch v : R) = 1 := Units.inv_mul _
    linear_combination (((h.ch v)⁻¹ : Rˣ) * D (h.ch v)) * h1 + (((h.ch u)⁻¹ : Rˣ) * D (h.ch u)) * h2

lemma hom_coord {A : Type*} [CommRing A] (f : IV →+ A) (v : IV) :
    f v = v.1 * f (Dvec 0) + v.2.1 * f (Dvec 1) + v.2.2.1 * f (Dvec 2) + v.2.2.2 * f (Dvec 3) := by
  have e : v = v.1 • Dvec 0 + v.2.1 • Dvec 1 + v.2.2.1 • Dvec 2 + v.2.2.2 • Dvec 3 := by
    obtain ⟨a, b, c, d⟩ := v
    rw [show Dvec 0 = (1, 0, 0, 0) by decide, show Dvec 1 = (0, 1, 0, 0) by decide, show Dvec 2 = (0, 0, 1, 0) by decide, show Dvec 3 = (0, 0, 0, 1) by decide]
    simp
  conv_lhs => rw [e]
  rw [map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]

/-- **the algebraic form of Lemma 9.6** -/
theorem ChLap.main (h : ChRel U) (l : ChLap Z W U) (v : IV) : Z (W (h.ch v)) = algebraMap ℂ R ((‖toC v‖ ^ 2 : ℝ) : ℂ) * h.ch v := by
  set p := h.ld Z l.Z_mul with hp
  set q := h.ld W l.W_mul with hq
  have eZ : ∀ v, Z (h.ch v) = h.ch v * p v := fun v => by
    change _ = (h.ch v : R) * (((h.ch v)⁻¹ : Rˣ) * Z (h.ch v)); rw [← mul_assoc, Units.mul_inv, one_mul]
  have eW : ∀ v, W (h.ch v) = h.ch v * q v := fun v => by
    change _ = (h.ch v : R) * (((h.ch v)⁻¹ : Rˣ) * W (h.ch v)); rw [← mul_assoc, Units.mul_inv, one_mul]
  have e1 : ∀ v, Z (W (h.ch v)) = h.ch v * (Z (q v) + p v * q v) := fun v => by rw [eW, l.Z_mul, eZ]; ring
  set z : IV →+ R := AddMonoidHom.mk' (fun v => Z (q v)) fun u v => by rw [map_add, l.Z_add] with hz
  have ez : ∀ v, Z (q v) = z v := fun _ => rfl
  have two : ∀ x : R, x + x = 0 → x = 0 := fun x hx => by
    have : algebraMap ℂ R (1 / 2) * (x + x) = x := by
      rw [← two_mul, ← mul_assoc, show (2 : R) = algebraMap ℂ R 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num
    rw [← this, hx, mul_zero]
  have e2 : ∀ i, z (Dvec i) + p (Dvec i) * q (Dvec i) = algebraMap ℂ R ((‖Dc i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have h1 := e1 (Dvec i)
    have h2 : (h.ch (Dvec i) : R) = U i := by rw [h.ch_D]; rfl
    have h3 := h1
    rw [h2, l.lap, ← h2, mul_comm] at h3
    exact ((h.ch (Dvec i)).isUnit.mul_left_cancel h3).symm
  have e3 : ∀ i, z (Dvec i) = 0 ∧ p (Dvec i) * q (Dvec i) = algebraMap ℂ R ((‖Dc i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have h1 := e2 i
    have h2 := e2 (negI i)
    rw [Dc_negI, norm_neg, Dvec_negI, map_neg, map_neg, map_neg] at h2
    have h3 : z (Dvec i) = 0 := two _ (by linear_combination h1 - h2)
    exact ⟨h3, by rw [h3, zero_add] at h1; exact h1⟩
  have e4 : z v = 0 := by rw [hom_coord, (e3 0).1, (e3 1).1, (e3 2).1, (e3 3).1]; ring
  have ns : ∀ i : Fin 24, i.1 < 12 → algebraMap ℂ R ((‖Dc i‖ ^ 2 : ℝ) : ℂ) = 1 := fun i hi => by rw [norm_Dc_short i hi]; simp
  have nl : ∀ i : Fin 24, ¬ i.1 < 12 → algebraMap ℂ R ((‖Dc i‖ ^ 2 : ℝ) : ℂ) = 2 + algebraMap ℂ R ((√3 : ℝ) : ℂ) := fun i hi => by
    rw [norm_Dc_long i hi, q_sq, Q, Complex.ofReal_add, map_add, Complex.ofReal_ofNat, map_ofNat]
  have d4 : Dvec 4 = (-1, 0, 1, 0) := by decide
  have d5 : Dvec 5 = (0, -1, 0, 1) := by decide
  have d12 : Dvec 12 = (1, 1, 0, 0) := by decide
  have d13 : Dvec 13 = (0, 1, 1, 0) := by decide
  have d14 : Dvec 14 = (0, 0, 1, 1) := by decide
  have d15 : Dvec 15 = (-1, 0, 1, 1) := by decide
  have f0 := (e3 0).2
  have f1 := (e3 1).2
  have f2 := (e3 2).2
  have f3 := (e3 3).2
  have f4 := (e3 4).2
  have f5 := (e3 5).2
  have f12 := (e3 12).2
  have f13 := (e3 13).2
  have f14 := (e3 14).2
  have f15 := (e3 15).2
  rw [ns _ (by decide)] at f0 f1 f2 f3 f4 f5
  rw [nl _ (by decide)] at f12 f13 f14 f15
  rw [hom_coord p (Dvec 4), hom_coord q (Dvec 4), d4] at f4
  rw [hom_coord p (Dvec 5), hom_coord q (Dvec 5), d5] at f5
  rw [hom_coord p (Dvec 12), hom_coord q (Dvec 12), d12] at f12
  rw [hom_coord p (Dvec 13), hom_coord q (Dvec 13), d13] at f13
  rw [hom_coord p (Dvec 14), hom_coord q (Dvec 14), d14] at f14
  rw [hom_coord p (Dvec 15), hom_coord q (Dvec 15), d15] at f15
  push_cast at f4 f5 f12 f13 f14 f15
  rw [e1, ez, e4, zero_add, mul_comm, hom_coord p v, hom_coord q v, norm_sq_toC]
  have ea : algebraMap ℂ R (((formA v : ℝ) + formB v * √3 : ℝ) : ℂ) = (formA v : R) + (formB v : R) * algebraMap ℂ R ((√3 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul, Complex.ofReal_intCast, Complex.ofReal_intCast, map_intCast, map_intCast]
  rw [ea]
  congr 1
  generalize p (Dvec 0) = p0 at *
  generalize p (Dvec 1) = p1 at *
  generalize p (Dvec 2) = p2 at *
  generalize p (Dvec 3) = p3 at *
  generalize q (Dvec 0) = q0 at *
  generalize q (Dvec 1) = q1 at *
  generalize q (Dvec 2) = q2 at *
  generalize q (Dvec 3) = q3 at *
  generalize algebraMap ℂ R ((√3 : ℝ) : ℂ) = s at *
  obtain ⟨a, b, c, d⟩ := v
  have g02 : p0 * q2 + p2 * q0 = 1 := by linear_combination -f4 + f0 + f2
  have g13 : p1 * q3 + p3 * q1 = 1 := by linear_combination -f5 + f1 + f3
  have g01 : p0 * q1 + p1 * q0 = s := by linear_combination f12 - f0 - f1
  have g12 : p1 * q2 + p2 * q1 = s := by linear_combination f13 - f1 - f2
  have g23 : p2 * q3 + p3 * q2 = s := by linear_combination f14 - f2 - f3
  have g03 : p0 * q3 + p3 * q0 = 0 := by linear_combination -f15 + f0 + f2 + f3 - g02 + g23
  simp only [formA, formB]
  push_cast
  linear_combination (a : R) ^ 2 * f0 + (b : R) ^ 2 * f1 + (c : R) ^ 2 * f2 + (d : R) ^ 2 * f3 + (a * c : R) * g02 + (b * d : R) * g13 + (a * b : R) * g01
    + (b * c : R) * g12 + (c * d : R) * g23 + (a * d : R) * g03
end
end Dodecagonal
