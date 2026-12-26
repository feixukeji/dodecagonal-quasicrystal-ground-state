import Dodecagonal.ZoneChk
import Dodecagonal.CirAlg

/-! # Sums over recursive families of polynomials, computed on lists -/

namespace Dodecagonal
namespace ZP
open Polynomial Cir

/-- the coefficient function -/
noncomputable def gf (l : List Z3) (n : ℕ) : ℝ := ev (l.getD n (0, 0))
lemma gf_nil (n : ℕ) : gf [] n = 0 := by simp [gf, ev]
lemma gf_zero (a : Z3) (l : List Z3) : gf (a :: l) 0 = ev a := rfl
lemma gf_succ (a : Z3) (l : List Z3) (n : ℕ) : gf (a :: l) (n + 1) = gf l n := by simp [gf]
lemma gf_ge {l : List Z3} {n : ℕ} (h : l.length ≤ n) : gf l n = 0 := by
  rw [gf, List.getD_eq_default _ _ h, ev_zero]

/-- the weighted sum of a family -/
noncomputable def fsum (F : ℕ → ℝ[X]) (l : List Z3) : ℝ[X] := ∑ i ∈ Finset.range l.length, C (gf l i) * F i
lemma fsum_cons (F : ℕ → ℝ[X]) (a : Z3) (l : List Z3) : fsum F (a :: l) = C (ev a) * F 0 + fsum (fun n => F (n + 1)) l := by
  rw [fsum, List.length_cons, Finset.sum_range_succ', gf_zero, add_comm]
  simp only [gf_succ]; rfl
lemma fsum_nil (F : ℕ → ℝ[X]) : fsum F [] = 0 := by simp [fsum]
lemma fsum_range (F : ℕ → ℝ[X]) (l : List Z3) {N : ℕ} (h : l.length ≤ N) : fsum F l = ∑ i ∈ Finset.range N, C (gf l i) * F i := by
  rw [fsum]
  refine Finset.sum_subset (Finset.range_mono h) fun i _ hi => ?_
  rw [gf_ge (not_lt.1 fun h' => hi (Finset.mem_range.2 h')), map_zero, zero_mul]

lemma P_eq_fsum : ∀ (l : List Z3) (n : ℕ), X ^ n * P l = fsum (fun i => X ^ (n + i)) l
  | [], n => by simp [P, fsum_nil]
  | a :: l, n => by
    have := P_eq_fsum l (n + 1)
    rw [fsum_cons, P_cons, mul_add, ← mul_assoc, ← pow_succ, this, add_zero, mul_comm]
    congr 1
    exact congrArg (fun F => fsum F l) (funext fun i => by rw [show n + 1 + i = n + (i + 1) by ring])
lemma P_sum (l : List Z3) : P l = ∑ i ∈ Finset.range l.length, C (gf l i) * X ^ i := by
  have := P_eq_fsum l 0
  simpa [fsum] using this
lemma coeff_P (l : List Z3) (n : ℕ) : (P l).coeff n = gf l n := by
  rw [P_sum]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [gf_ge (not_lt.1 fun h' => h (Finset.mem_range.2 h'))]

/-- the sum `∑ l_i F_i` for a family with a two-step recursion `F_(n+2) = A F_(n+1) + B F_n` -/
def two (A B : List Z3) : List Z3 → List Z3 → List Z3 → List Z3
  | [], _, _ => []
  | a :: l, p, q => padd (psmul a p) (two A B l q (padd (pmul A q) (pmul B p)))
lemma two_spec {A B : List Z3} {F : ℕ → ℝ[X]} (hF : ∀ n, F (n + 2) = P A * F (n + 1) + P B * F n) : ∀ (l p q : List Z3) (n : ℕ),
    P p = F n → P q = F (n + 1) → P (two A B l p q) = fsum (fun i => F (n + i)) l
  | [], p, q, n, _, _ => by simp [two, P, fsum_nil]
  | a :: l, p, q, n, h1, h2 => by
    rw [two, P_add, P_smul, fsum_cons, two_spec hF l _ _ (n + 1) h2 (by rw [P_add, P_mul, P_mul, h1, h2, hF]), h1, add_zero]
    congr 1
    exact congrArg (fun F => fsum F l) (funext fun i => by rw [show n + 1 + i = n + (i + 1) by ring])

/-- the same for a three-step recursion `F_(n+3) = A F_(n+2) + B F_(n+1) + D F_n` -/
def three (A B D : List Z3) : List Z3 → List Z3 → List Z3 → List Z3 → List Z3
  | [], _, _, _ => []
  | a :: l, p, q, s => padd (psmul a p) (three A B D l q s (padd (pmul A s) (padd (pmul B q) (pmul D p))))
lemma three_spec {A B D : List Z3} {F : ℕ → ℝ[X]} (hF : ∀ n, F (n + 3) = P A * F (n + 2) + (P B * F (n + 1) + P D * F n)) : ∀ (l p q s : List Z3) (n : ℕ),
    P p = F n → P q = F (n + 1) → P s = F (n + 2) → P (three A B D l p q s) = fsum (fun i => F (n + i)) l
  | [], p, q, s, n, _, _, _ => by simp [three, P, fsum_nil]
  | a :: l, p, q, s, n, h1, h2, h3 => by
    rw [three, P_add, P_smul, fsum_cons, three_spec hF l _ _ _ (n + 1) h2 h3 (by rw [P_add, P_mul, P_add, P_mul, P_mul, h1, h2, h3, hF]), h1, add_zero]
    congr 1
    exact congrArg (fun F => fsum F l) (funext fun i => by rw [show n + 1 + i = n + (i + 1) by ring])

/-- the sum `∑ l_i b^i` -/
def pows (b : List Z3) : List Z3 → List Z3 → List Z3
  | [], _ => []
  | a :: l, p => padd (psmul a p) (pows b l (pmul b p))
lemma pows_spec (b : List Z3) : ∀ (l p : List Z3) (n : ℕ), P p = P b ^ n → P (pows b l p) = fsum (fun i => P b ^ (n + i)) l
  | [], p, n, _ => by simp [pows, P, fsum_nil]
  | a :: l, p, n, h => by
    rw [pows, P_add, P_smul, fsum_cons, pows_spec b l _ (n + 1) (by rw [P_mul, h, pow_succ']), h, add_zero]
    congr 1
    exact congrArg (fun F => fsum F l) (funext fun i => by rw [show n + 1 + i = n + (i + 1) by ring])

/-! ### Chebyshev sums -/

def chb (l : List Z3) : List Z3 := two [(0, 0), (2, 0)] [(-1, 0)] l [(1, 0)] [(0, 0), (1, 0)]
lemma chb_spec (l : List Z3) : P (chb l) = fsum (fun n => Chebyshev.T ℝ (n : ℕ)) l := by
  have h := two_spec (A := [(0, 0), (2, 0)]) (B := [(-1, 0)]) (F := fun n => Chebyshev.T ℝ (n : ℕ)) (fun n => by
    push_cast
    rw [Chebyshev.T_add_two]
    simp only [P, ev_int]; push_cast
    simp only [map_neg, map_one, map_zero, map_ofNat]; ring) l [(1, 0)] [(0, 0), (1, 0)] 0
    (by simp [P, ev_int]) (by simp [P, ev_int])
  simpa [chb] using h

/-! ### The mirror polynomial -/

/-- `r = 2 + √3` -/
lemma ev_r : ev (2, 1) = 2 + √3 := by simp [ev]

def mir (l : List Z3) : List Z3 := two [(0, 0), (-1, 0)] [(8, 4), (-3, -1)] l [(2, 0)] [(0, 0), (-1, 0)]
lemma mir_spec (l : List Z3) : P (mir l) = mirror (2 + √3) (P l) := by
  have h := two_spec (A := [(0, 0), (-1, 0)]) (B := [(8, 4), (-3, -1)]) (F := fun n => Ps (-X) (X * C (1 + (2 + √3)) - C (4 * (2 + √3))) n) (fun n => by
    simp only [Ps, P, ev]; push_cast
    simp only [map_neg, map_one, map_zero, map_ofNat, map_add, map_mul]; ring) l [(2, 0)] [(0, 0), (-1, 0)] 0
    (by simp only [Ps, P, ev_int]; push_cast; simp only [map_ofNat]; ring) (by simp only [Ps, P, ev_int]; push_cast; simp only [map_neg, map_one, map_zero]; ring)
  rw [mir, h, P_sum, fsum]
  unfold Cir.mirror
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul_X_pow_eq_monomial, Ls_mon, zero_add, smul_eq_C_mul]

/-! ### Three roots -/

/-- `∑ l_n P_n` where `P_n` are the power sums of three roots with `e₁ = E`, `e₂ = X`, `e₃ = E²-4-2X` -/
def tri (E : Z3) (l : List Z3) : List Z3 :=
  three [E] [(0, 0), (-1, 0)] [zadd (zmul E E) (-4, 0), (-2, 0)] l [(3, 0)] [E] [zmul E E, (-2, 0)]
lemma tri_spec (E : Z3) (l : List Z3) :
    (P l).sum (fun n c => C c * Pt (C (ev E)) X (C (ev E ^ 2 - 4) - 2 * X) n) = P (tri E l) := by
  have h := three_spec (A := [E]) (B := [(0, 0), (-1, 0)]) (D := [zadd (zmul E E) (-4, 0), (-2, 0)])
    (F := fun n => Pt (C (ev E)) X (C (ev E ^ 2 - 4) - 2 * X) n) (fun n => by
    simp only [Pt, P, ev_int, ev_add, ev_mul]; push_cast
    simp only [map_neg, map_one, map_zero, map_ofNat, map_add, map_mul, map_sub, map_pow]; ring) l [(3, 0)] [E] [zmul E E, (-2, 0)] 0
    (by simp only [Pt, P, ev_int]; push_cast; simp only [map_ofNat]; ring) (by simp only [Pt, P]; ring)
    (by simp only [Pt, P, ev_int, ev_mul]; push_cast; simp only [map_neg, map_ofNat, map_mul]; ring)
  rw [tri, h, fsum]
  rcases l with _ | ⟨a, l⟩
  · simp [P]
  rw [sum_over_range' _ (fun n => by simp) (a :: l).length]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_P, zero_add]
  · rw [List.length_cons, Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_P, gf_ge (by simpa using hN)]

/-! ### Even and odd parts -/

def evs : List Z3 → List Z3
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evs l
def ods : List Z3 → List Z3
  | [] => []
  | [_] => []
  | _ :: b :: l => b :: ods l
lemma P_split : ∀ l : List Z3, P l = (P (evs l)).comp (X ^ 2) + X * (P (ods l)).comp (X ^ 2)
  | [] => by simp [evs, ods, P]
  | [a] => by simp [evs, ods, P]
  | a :: b :: l => by
    simp only [evs, ods, P, add_comp, mul_comp, C_comp, X_comp, P_split l]; ring
lemma gf_evs : ∀ (l : List Z3) (m : ℕ), gf (evs l) m = gf l (2 * m)
  | [], m => by simp [evs, gf_nil]
  | [a], 0 => rfl
  | [a], m + 1 => by rw [evs, gf_succ, gf_nil, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, gf_succ, gf_nil]
  | a :: b :: l, 0 => rfl
  | a :: b :: l, m + 1 => by rw [evs, gf_succ, gf_evs l m, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, gf_succ, gf_succ]

lemma sum_even_odd (f : ℕ → ℝ[X]) (M : ℕ) : ∑ i ∈ Finset.range (2 * M), f i = ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

/-- `∑ (3 e_m - o_m)` -/
def alt : List Z3 → Z3
  | [] => (0, 0)
  | [a] => zmul (3, 0) a
  | a :: b :: l => zadd (zadd (zmul (3, 0) a) (zneg b)) (alt l)
lemma alt_spec : ∀ (l : List Z3) (M : ℕ), l.length ≤ 2 * M → ev (alt l) = ∑ m ∈ Finset.range M, (3 * gf l (2 * m) - gf l (2 * m + 1))
  | [], M, _ => by simp [alt, gf_nil, ev_zero]
  | [a], 0, h => by simp at h
  | [a], M + 1, _ => by
    rw [Finset.sum_range_succ', alt, ev_mul, ev_int, Finset.sum_eq_zero]
    · simp only [Nat.mul_zero, zero_add, gf_zero, gf_succ, gf_nil]; push_cast; ring
    · intro m _
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, gf_succ, gf_succ, gf_nil, gf_nil]; ring
  | a :: b :: l, 0, h => by simp at h
  | a :: b :: l, M + 1, h => by
    rw [Finset.sum_range_succ', alt, ev_add, ev_add, ev_mul, ev_neg, ev_int, alt_spec l M (by simp only [List.length_cons] at h; omega)]
    have : ∀ m ∈ Finset.range M, 3 * gf (a :: b :: l) (2 * (m + 1)) - gf (a :: b :: l) (2 * (m + 1) + 1) = 3 * gf l (2 * m) - gf l (2 * m + 1) := by
      intro m _
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, gf_succ, gf_succ, gf_succ, gf_succ]
    rw [Finset.sum_congr rfl this]
    simp only [Nat.mul_zero, zero_add, gf_zero, gf_succ]; push_cast; ring

end ZP
end Dodecagonal
