import Dodecagonal.Ident

/-! # `P_t = Σ_t` up to functionals vanishing on the circles -/

universe u

namespace Dodecagonal
open DiffTr

variable {L T : ℝ} (Ce : Cert L T)

namespace Cert
noncomputable def P11 : Polynomial ℝ := Ce.p1 - Ce.c ^ 2 * Ce.k1
noncomputable def Pqq : Polynomial ℝ := Ce.pq - Ce.c ^ 2 * Ce.kq
noncomputable def P1q : Polynomial ℝ := Ce.pC - Ce.c ^ 2 * Ce.km

variable {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A)

/-- the quadratic form of the matrix `G̃` -/
noncomputable def GQ (x y z : A) : ℂ := δ.bl Ce.P11 x x + δ.bl Ce.Pqq y y + δ.bl Ce.pS z z + 2 * δ.bl Ce.P1q x y + 2 * δ.bl Ce.pA x z + 2 * δ.bl Ce.pB y z

/-- the angular momentum terms -/
noncomputable def ZQ (a b : A) : ℂ := ∑ m ∈ Finset.range Ce.M, ((Ce.κ1 m : ℂ) * δ.bl (Ce.c ^ 2) (δ.zm 1 false m a a) (δ.zm 1 true m a a)
  + (Ce.κq m : ℂ) * δ.bl (Ce.c ^ 2) (δ.zm (1 / rr) false m b b) (δ.zm (1 / rr) true m b b)
  + (Ce.κm m : ℂ) * (δ.bl (Ce.c ^ 2) (δ.zm 1 false m a a) (δ.zm (1 / rr) true m b b) + δ.bl (Ce.c ^ 2) (δ.zm 1 true m a a) (δ.zm (1 / rr) false m b b)))

/-- the sum of squares `L Σ_t` -/
noncomputable def SQ (a b : A) : ℂ := Ce.GQ δ (a * a + (-2 : ℂ) • (a + b)) (b * b + (-2 : ℂ) • (a + b)) ((2 : ℂ) • (a * b) + (-4 : ℂ) • (a + b))
  - δ.bl Ce.pδ (δ.jj a b) (δ.jj a b) + Ce.ZQ δ a b + 2 * Ce.b1 * δ.tr (a * a) + 2 * Ce.bq * δ.tr (b * b) + (1128 * T - 96 * L) * δ.tr 1

end Cert

/-- `L P_t` -/
noncomputable def PtL (L T : ℝ) {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A) (ψ : A) : ℂ :=
  T / 3 * δ.tr (ψ * ψ * ψ * ψ) - L * δ.tr (ψ * ψ * ψ) + (12 * L - 94 * T) * δ.tr (ψ * ψ) + (1128 * T - 96 * L) * δ.tr 1

namespace Cert
variable {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A)

noncomputable def R1 : Polynomial ℝ := Polynomial.C 2 * Ce.P11 + Polynomial.C 2 * Ce.P1q + Polynomial.C 4 * Ce.pA
noncomputable def R2 : Polynomial ℝ := Polynomial.C 2 * Ce.P1q + Polynomial.C 2 * Ce.Pqq + Polynomial.C 4 * Ce.pB
noncomputable def R3 : Polynomial ℝ := Polynomial.C 2 * Ce.pA + Polynomial.C 2 * Ce.pB + Polynomial.C 4 * Ce.pS
noncomputable def R0 : Polynomial ℝ := Polynomial.C 2 * Ce.R1 + Polynomial.C 2 * Ce.R2 + Polynomial.C 4 * Ce.R3

lemma GQ_expand (x y z s : A) : Ce.GQ δ (x + (-2 : ℂ) • s) (y + (-2 : ℂ) • s) ((2 : ℂ) • z + (-4 : ℂ) • s)
    = δ.bl Ce.P11 x x + δ.bl Ce.Pqq y y + 4 * δ.bl Ce.pS z z + 2 * δ.bl Ce.P1q x y + 4 * δ.bl Ce.pA x z + 4 * δ.bl Ce.pB y z
      - 2 * δ.bl Ce.R1 s x - 2 * δ.bl Ce.R2 s y - 4 * δ.bl Ce.R3 s z + δ.bl Ce.R0 s s := by
  simp only [GQ, R0, R1, R2, R3, bl_add, bl_C, bl_add_left, bl_add_right, bl_smul_left, bl_smul_right]
  simp only [fun F => δ.bl_symm F x s, fun F => δ.bl_symm F y s, fun F => δ.bl_symm F z s]
  push_cast; ring

lemma ZQ_eq (a b : A) : Ce.ZQ δ a b = (δ.BF Ce.p1 Ce.k1 Ce.c Ce.M Ce.κ1 1 1 a a a a - δ.bl Ce.P11 (a * a) (a * a))
    + (δ.BF Ce.pq Ce.kq Ce.c Ce.M Ce.κq (1 / rr) (1 / rr) b b b b - δ.bl Ce.Pqq (b * b) (b * b))
    + 2 * (δ.BF Ce.pC Ce.km Ce.c Ce.M Ce.κm 1 (1 / rr) a a b b - δ.bl Ce.P1q (a * a) (b * b)) := by
  simp only [BF, P11, Pqq, P1q, add_sub_cancel_left, ZQ]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [δ.bl_symm _ (δ.zm 1 true m a a) (δ.zm 1 false m a a), δ.bl_symm _ (δ.zm (1 / rr) true m b b) (δ.zm (1 / rr) false m b b)]
  push_cast; ring

lemma R1_1 : 2 * Ce.R1.eval 1 = L := by
  have := Ce.w1; simp only [R1, P11, P1q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Ce.c1]; linarith
lemma R2_r : 2 * Ce.R2.eval rr = L := by
  have := Ce.wq; simp only [R2, Pqq, P1q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Ce.cr]; linarith
lemma R31 : 2 * (2 * Ce.R3.eval 1 + Ce.R1.eval rr) = 3 * L := by
  have := Ce.w3; simp only [R3, R1, P11, P1q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Ce.cr]; linarith
lemma R32 : 2 * (Ce.R2.eval 1 + 2 * Ce.R3.eval rr) = 3 * L := by
  have := Ce.w4; simp only [R3, R2, Pqq, P1q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Ce.c1]; linarith
lemma R0_1 : Ce.R0.eval 1 + 2 * Ce.b1 = 12 * L - 94 * T := by
  have := Ce.g1; simp only [R0, R3, R2, R1, P11, Pqq, P1q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Ce.c1]; linarith
lemma R0_r : Ce.R0.eval rr + 2 * Ce.bq = 12 * L - 94 * T := by
  have := Ce.gq; simp only [R0, R3, R2, R1, P11, Pqq, P1q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Ce.cr]; linarith

/-- **the identity**: `L (Σ_t - P_t)` vanishes on the circles -/
theorem identity : Nul.{u} (fun _ _ _ δ a b => Ce.SQ δ a b - PtL L T δ (a + b)) := by
  have q1 := ((nul_aaaa.{u} Ce).nul (by norm_num)).smul (1 / 3)
  have q2 := ((nul_bbbb.{u} Ce).nul (by norm_num)).smul (1 / 3)
  have q3 := ((nul_aabb.{u} Ce).nul (by norm_num)).smul 2
  have q4 := ((nul_aaab.{u} Ce).nul (by norm_num)).smul (4 / 3)
  have q5 := ((nul_bbba.{u} Ce).nul (by norm_num)).smul (4 / 3)
  have c1 := ((nul3.{u} false false false Ce.R1).nul (by norm_num)).smul (-2)
  have c2 := ((nul3.{u} true false false Ce.R1).nul (by norm_num)).smul (-2)
  have c3 := ((nul3.{u} false true true Ce.R2).nul (by norm_num)).smul (-2)
  have c4 := ((nul3.{u} true true true Ce.R2).nul (by norm_num)).smul (-2)
  have c5 := ((nul3.{u} false false true Ce.R3).nul (by norm_num)).smul (-4)
  have c6 := ((nul3.{u} true false true Ce.R3).nul (by norm_num)).smul (-4)
  have d1 := nul2.{u} false false Ce.R0
  have d2 := nul2.{u} true true Ce.R0
  have d3 := (nul2.{u} false true Ce.R0).smul 2
  have d4 := nul_ab.{u}.smul (2 * Ce.R0.eval 1 - 2 * (12 * L - 94 * T))
  refine (((((((((((((((q1.add q2).add q3).add q4).add q5).add c1).add c2).add c3).add c4).add c5).add c6).add d1).add d2).add d3).add d4)).congr fun A _ _ δ a b => ?_
  simp only [cond_true, cond_false, rsq_t, rsq_f]
  rw [SQ, GQ_expand, ZQ_eq, PtL]
  simp only [bl_add_left, bl_add_right]
  rw [δ.bl_symm Ce.R0 b a]
  have e1 : δ.tr ((a + b) * (a + b)) = δ.tr (a * a) + 2 * δ.tr (a * b) + δ.tr (b * b) := by
    rw [show (a + b) * (a + b) = a * a + (2 : ℂ) • (a * b) + b * b by rw [two_smul]; ring, map_add, map_add, map_smul, smul_eq_mul]
  have e2 : δ.tr ((a + b) * (a + b) * (a + b)) = δ.tr (a * a * a) + 3 * δ.tr (a * a * b) + 3 * δ.tr (a * b * b) + δ.tr (b * b * b) := by
    rw [show (a + b) * (a + b) * (a + b) = a * a * a + (3 : ℂ) • (a * a * b) + (3 : ℂ) • (a * b * b) + b * b * b by rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul, add_smul, add_smul, one_smul]; ring,
      map_add, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have e3 : δ.tr ((a + b) * (a + b) * (a + b) * (a + b)) = δ.tr (a * a * a * a) + 4 * δ.tr (a * a * a * b) + 6 * δ.tr (a * a * b * b) + 4 * δ.tr (b * b * b * a) + δ.tr (b * b * b * b) := by
    rw [show (a + b) * (a + b) * (a + b) * (a + b) = a * a * a * a + (4 : ℂ) • (a * a * a * b) + (6 : ℂ) • (a * a * b * b) + (4 : ℂ) • (b * b * b * a) + b * b * b * b by
      simp only [Algebra.smul_def, map_ofNat]; ring, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [e1, e2, e3, show b * a * a = a * a * b by ring, show b * a * b = a * b * b by ring, mul_comm b a]
  have h1 : (2 * Ce.R1.eval 1 : ℂ) = L := by exact_mod_cast Ce.R1_1
  have h2 : (2 * Ce.R2.eval rr : ℂ) = L := by exact_mod_cast Ce.R2_r
  have h3 : (2 * (2 * Ce.R3.eval 1 + Ce.R1.eval rr) : ℂ) = 3 * L := by exact_mod_cast Ce.R31
  have h4 : (2 * (Ce.R2.eval 1 + 2 * Ce.R3.eval rr) : ℂ) = 3 * L := by exact_mod_cast Ce.R32
  have h5 : (Ce.R0.eval 1 + 2 * Ce.b1 : ℂ) = 12 * L - 94 * T := by exact_mod_cast Ce.R0_1
  have h6 : (Ce.R0.eval rr + 2 * Ce.bq : ℂ) = 12 * L - 94 * T := by exact_mod_cast Ce.R0_r
  linear_combination (-δ.tr (a * a * a)) * h1 - δ.tr (b * b * b) * h2 - δ.tr (a * a * b) * h3 - δ.tr (a * b * b) * h4 + δ.tr (a * a) * h5 + δ.tr (b * b) * h6

end Cert
end Dodecagonal
