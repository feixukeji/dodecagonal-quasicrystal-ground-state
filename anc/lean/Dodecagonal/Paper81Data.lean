import Dodecagonal.Split2
import Dodecagonal.Paper81Chk
import Dodecagonal.Paper81Cm
import Dodecagonal.Extend

/-! # The data and the conditions of Section 8

The objects are those of the paper: polynomials `h_A, h_B, h_C, h_D`, the coefficients `g^(n)` in the Chebyshev bases, the numbers `β, γ, b₁, b_q`. -/

namespace Dodecagonal
open Polynomial Matrix

namespace P81

/-- the data for one parameter `t` -/
structure Data where
  (hA hB hC hD : ℝ[X])
  /-- the coefficients `g^(n)` are used for `n < N` -/
  N : ℕ
  (c11 cqq c1q : ℕ → ℝ)
  (β γ b₁ b_q : ℝ)

namespace Data
variable (D : Data)

/-- basis `T_n((τ-2)/2)` -/
noncomputable def g11 : ℝ[X] := ∑ n ∈ Finset.range D.N, C (D.c11 n) * (Chebyshev.T ℝ n).comp (C (1 / 2) * (X - C 2))
/-- basis `T_n((τ-2q²)/(2q²))` -/
noncomputable def gqq : ℝ[X] := ∑ n ∈ Finset.range D.N, C (D.cqq n) * (Chebyshev.T ℝ n).comp (C (1 / (2 * q ^ 2)) * (X - C (2 * q ^ 2)))
/-- basis `T_n(u/2q)` for even `n` and `2q T_n(u/2q)` for odd `n`, `u = τ - 1 - q²` -/
noncomputable def g1q : ℝ[X] := ∑ n ∈ Finset.range D.N, C (D.c1q n) * (C (if Even n then 1 else 2 * q) * (Chebyshev.T ℝ n).comp (C (1 / (2 * q)) * (X - C (1 + q ^ 2))))
/-- `w(τ) = q² - (τ-1-q²)²/4` -/
noncomputable def w : ℝ[X] := C (q ^ 2) - C (1 / 4) * (X - C (1 + q ^ 2)) ^ 2
/-- `δ = (g_1q - h_D)/(2w)` -/
noncomputable def δ : ℝ[X] := (D.g1q - D.hD) / (C 2 * w)
/-- the matrix `G(τ)` -/
noncomputable def G (τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![D.g11.eval τ, D.hC.eval τ, D.hA.eval τ; D.hC.eval τ, D.gqq.eval τ, D.hB.eval τ; D.hA.eval τ, D.hB.eval τ, 1 / 2 * (D.g1q.eval τ + D.hD.eval τ)]
/-- the matrix `K_n` -/
def Kn (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := !![-2 * D.c11 n, -2 * D.c1q n; -2 * D.c1q n, -2 * D.cqq n]
/-- the even `n ≥ 2` that occur -/
def evn : Finset ℕ := (Finset.range D.N).filter fun n => 2 ≤ n ∧ Even n
/-- the two radii -/
noncomputable def rad : Fin 2 → ℝ := ![1, q]
/-- the matrix `K(τ)` -/
noncomputable def K (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ∑ n ∈ D.evn, D.Kn n i j * (1 - τ / (4 * rad i ^ 2)) ^ (n / 2) * (1 - τ / (4 * rad j ^ 2)) ^ (n / 2)
/-- `K(τ)` placed in the `(1,q)` block -/
noncomputable def K3 (τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![D.K τ 0 0, D.K τ 0 1, 0; D.K τ 1 0, D.K τ 1 1, 0; 0, 0, 0]
/-- `H_ρρ' = 3t - 2 g^(0)` -/
def H (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![3 * t - 2 * D.c11 0, 3 * t - 2 * D.c1q 0; 3 * t - 2 * D.c1q 0, 3 * t - 2 * D.cqq 0]
/-- the matrix `Y` -/
def Y (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![3384 * t - 96, D.b₁, D.b_q; D.b₁, D.H t 0 0, D.H t 0 1; D.b_q, D.H t 1 0, D.H t 1 1]
/-- `g₀¹`, `g₀^q` -/
def g₀1 (t : ℝ) : ℝ := 12 - 282 * t - 2 * D.b₁
def g₀q (t : ℝ) : ℝ := 12 - 282 * t - 2 * D.b_q
/-- the prescribed values `x¹(1)`, `x^q(q²)` -/
noncomputable def x1 : Fin 3 → ℝ := ![-(1 / 2), -(3 / 2) - 2 * D.γ, D.β]
noncomputable def xq : Fin 3 → ℝ := ![-(3 / 2) - 2 * D.β, -(1 / 2), D.γ]

/-- **the conditions (I1)-(I4), (P1)-(P4)** of Section 8.2, and the definition of `h_C` -/
structure Cond (t : ℝ) : Prop where
  N_pos : 0 < D.N
  hC_def : ∀ τ a b : ℂ, a ^ 2 = 1 - τ / 4 → b ^ 2 = (q : ℂ) ^ 2 - τ / 4 → aeval τ D.hC = 3 * t - aeval ((a + b) ^ 2) D.hD - aeval ((b - a) ^ 2) D.hD
  I1 : ∀ k₁ k₂ k₃ k₄ : ℂ, ‖k₁‖ = 1 → ‖k₂‖ = 1 → ‖k₃‖ = 1 → ‖k₄‖ = q → k₁ + k₂ + k₃ + k₄ = 0 →
    D.hA.eval (‖k₁ + k₂‖ ^ 2) + D.hA.eval (‖k₁ + k₃‖ ^ 2) + D.hA.eval (‖k₂ + k₃‖ ^ 2) = 3 * t
  I2 : ∀ k₁ k₂ k₃ k₄ : ℂ, ‖k₁‖ = q → ‖k₂‖ = q → ‖k₃‖ = q → ‖k₄‖ = 1 → k₁ + k₂ + k₃ + k₄ = 0 →
    D.hB.eval (‖k₁ + k₂‖ ^ 2) + D.hB.eval (‖k₁ + k₃‖ ^ 2) + D.hB.eval (‖k₂ + k₃‖ ^ 2) = 3 * t
  I3 : D.g11.eval 4 + 2 * D.g11.eval 0 = 3 * t ∧ D.gqq.eval (4 * q ^ 2) + 2 * D.gqq.eval 0 = 3 * t
  I4 : D.g1q.eval ((q + 1) ^ 2) = D.hD.eval ((q + 1) ^ 2) ∧ D.g1q.eval ((q - 1) ^ 2) = D.hD.eval ((q - 1) ^ 2)
  P1 : ∀ τ, 0 ≤ τ → ∀ v : Fin 3 → ℝ, (v 0 ≠ 0 → τ ≤ 4.001) → (v 1 ≠ 0 → τ ≤ 4 * q ^ 2 + 0.001) → (v 2 ≠ 0 → (q - 1) ^ 2 - 0.001 ≤ τ ∧ τ ≤ (q + 1) ^ 2 + 0.001) →
    0 ≤ v ⬝ᵥ (D.G τ *ᵥ v)
  P1' : ∀ τ, (q - 1) ^ 2 - 0.001 ≤ τ → τ ≤ (q + 1) ^ 2 + 0.001 → 0 ≤ D.δ.eval τ
  P2 : ∀ τ, 0 ≤ τ → τ ≤ 1 / 20 → (Matrix.of fun i j : Fin 2 => D.G τ i.castSucc j.castSucc - D.K τ i j).PosSemidef
  P3 : ∀ n ∈ D.evn, (D.Kn n).PosSemidef
  P3' : (D.Y t).PosSemidef
  P4 : (blk (D.g₀1 t) D.x1 (D.G 1)).PosSemidef ∧ ∃ v, LinearMap.ker (Matrix.toLin' (blk (D.g₀1 t) D.x1 (D.G 1))) = Submodule.span ℝ {Sum.elim (fun _ => 1) v}
  P4' : (blk (D.g₀q t) D.xq (D.G (q ^ 2))).PosSemidef ∧ ∃ v, LinearMap.ker (Matrix.toLin' (blk (D.g₀q t) D.xq (D.G (q ^ 2)))) = Submodule.span ℝ {Sum.elim (fun _ => 1) v}

lemma T_pm (n : ℕ) : (Chebyshev.T ℝ n).eval (-1) = (-1) ^ n := by
  rw [Chebyshev.T_eval_neg_one]; simp [Int.negOnePow_def]
lemma g11_0 : D.g11.eval 0 = ∑ n ∈ Finset.range D.N, D.c11 n * (-1) ^ n := by
  rw [g11, eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← T_pm]; simp
lemma g11_4 : D.g11.eval 4 = ∑ n ∈ Finset.range D.N, D.c11 n := by
  rw [g11, eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X]
  rw [show 1 / 2 * (4 - 2) = (1 : ℝ) by norm_num, Chebyshev.T_eval_one, mul_one]
lemma gqq_0 : D.gqq.eval 0 = ∑ n ∈ Finset.range D.N, D.cqq n * (-1) ^ n := by
  rw [gqq, eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have := q_pos.ne'
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X]
  rw [show 1 / (2 * q ^ 2) * (0 - 2 * q ^ 2) = (-1 : ℝ) by field_simp; ring, T_pm]
lemma gqq_4 : D.gqq.eval (4 * q ^ 2) = ∑ n ∈ Finset.range D.N, D.cqq n := by
  rw [gqq, eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have := q_pos.ne'
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X]
  rw [show 1 / (2 * q ^ 2) * (4 * q ^ 2 - 2 * q ^ 2) = (1 : ℝ) by field_simp; ring, Chebyshev.T_eval_one, mul_one]
lemma g1q_pm : D.g1q.eval ((q + 1) ^ 2) + D.g1q.eval ((q - 1) ^ 2) = ∑ n ∈ Finset.range D.N, D.c1q n * (if Even n then 2 else 0) := by
  rw [g1q, eval_finsetSum, eval_finsetSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have := q_pos.ne'
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X]
  rw [show 1 / (2 * q) * ((q + 1) ^ 2 - (1 + q ^ 2)) = (1 : ℝ) by field_simp; ring, show 1 / (2 * q) * ((q - 1) ^ 2 - (1 + q ^ 2)) = (-1 : ℝ) by field_simp; ring, Chebyshev.T_eval_one, T_pm]
  split_ifs with h
  · rw [h.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; ring
lemma K_0 (i j : Fin 2) : D.K 0 i j = ∑ n ∈ Finset.range D.N, if 2 ≤ n ∧ Even n then D.Kn n i j else 0 := by
  rw [← Finset.sum_filter]
  simp only [K, of_apply]
  exact Finset.sum_congr rfl fun n _ => by simp
variable {D} {t : ℝ}
lemma sum0 (hN : 0 < D.N) (c : ℕ → ℝ) : c 0 = ∑ n ∈ Finset.range D.N, if n = 0 then c n else 0 := by
  rw [Finset.sum_ite_eq' (Finset.range D.N) 0 c, if_pos (Finset.mem_range.2 hN)]
/-- `G̃(0) = H` on the `(1,q)` block: the entry `(1,1)` -/
lemma H_11 (hN : 0 < D.N) (I3 : D.g11.eval 4 + 2 * D.g11.eval 0 = 3 * t) : D.g11.eval 0 - D.K 0 0 0 = 3 * t - 2 * D.c11 0 := by
  rw [← I3, g11_0, g11_4, K_0, sum0 hN D.c11]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Kn, of_apply, cons_val_zero]
  rcases Nat.even_or_odd n with h | h
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have h2 : 2 ≤ n := by obtain ⟨k, hk⟩ := h; omega
      simp only [h.neg_one_pow, h2, h, h0.ne', and_self, if_true, if_false]; ring
  · have h2 : ¬ Even n := Nat.not_even_iff_odd.2 h
    have h0 : n ≠ 0 := by rintro rfl; exact h2 (by simp)
    simp only [h.neg_one_pow, h2, h0, and_false, if_false]; ring
lemma H_qq (hN : 0 < D.N) (I3 : D.gqq.eval (4 * q ^ 2) + 2 * D.gqq.eval 0 = 3 * t) : D.gqq.eval 0 - D.K 0 1 1 = 3 * t - 2 * D.cqq 0 := by
  rw [← I3, gqq_0, gqq_4, K_0, sum0 hN D.cqq]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Kn, of_apply, cons_val_zero, cons_val_one]
  rcases Nat.even_or_odd n with h | h
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have h2 : 2 ≤ n := by obtain ⟨k, hk⟩ := h; omega
      simp only [h.neg_one_pow, h2, h, h0.ne', and_self, if_true, if_false]; ring
  · have h2 : ¬ Even n := Nat.not_even_iff_odd.2 h
    have h0 : n ≠ 0 := by rintro rfl; exact h2 (by simp)
    simp only [h.neg_one_pow, h2, h0, and_false, if_false]; ring
lemma H_1q (hN : 0 < D.N) (hC : ∀ τ a b : ℂ, a ^ 2 = 1 - τ / 4 → b ^ 2 = (q : ℂ) ^ 2 - τ / 4 → aeval τ D.hC = 3 * t - aeval ((a + b) ^ 2) D.hD - aeval ((b - a) ^ 2) D.hD)
    (I4 : D.g1q.eval ((q + 1) ^ 2) = D.hD.eval ((q + 1) ^ 2) ∧ D.g1q.eval ((q - 1) ^ 2) = D.hD.eval ((q - 1) ^ 2)) : D.hC.eval 0 - D.K 0 0 1 = 3 * t - 2 * D.c1q 0 := by
  have h1 : D.hC.eval 0 = 3 * t - D.hD.eval ((q + 1) ^ 2) - D.hD.eval ((q - 1) ^ 2) := by
    have h := hC 0 1 q (by norm_num) (by norm_num)
    have e : ∀ (x : ℝ) (F : ℝ[X]), aeval (x : ℂ) F = ((F.eval x : ℝ) : ℂ) := fun x F => by
      rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, show ((1 : ℂ) + q) ^ 2 = (((q + 1) ^ 2 : ℝ) : ℂ) by push_cast; ring, show ((q : ℂ) - 1) ^ 2 = (((q - 1) ^ 2 : ℝ) : ℂ) by push_cast; ring, e, e, e] at h
    exact_mod_cast h
  have h2 := D.g1q_pm
  rw [I4.1, I4.2] at h2
  have h3 : D.hC.eval 0 = 3 * t - ∑ n ∈ Finset.range D.N, D.c1q n * (if Even n then 2 else 0) := by rw [← h2, h1]; ring
  have h4 : ∑ n ∈ Finset.range D.N, D.c1q n * (if Even n then 2 else 0) + D.K 0 0 1 = 2 * D.c1q 0 := by
    rw [K_0, sum0 hN D.c1q, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Kn, of_apply, cons_val_zero, cons_val_one]
    rcases Nat.even_or_odd n with h | h
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp; ring
      · have h2 : 2 ≤ n := by obtain ⟨k, hk⟩ := h; omega
        simp only [h2, h, h0.ne', and_self, if_true, if_false]; ring
    · have h2 : ¬ Even n := Nat.not_even_iff_odd.2 h
      have h0 : n ≠ 0 := by rintro rfl; exact h2 (by simp)
      simp only [h2, h0, and_false, if_false]; ring
  linarith

end Data
end P81
end Dodecagonal
