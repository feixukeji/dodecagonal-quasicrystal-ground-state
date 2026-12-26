import Dodecagonal.Fam

/-! # From the integer data to the certificate over the reals

All polynomials of the certificate are multiplied by the common denominator `L`. -/

namespace Dodecagonal
open Polynomial Cir ZP

/-- `r = q² = 2 + √3` -/
noncomputable def rr : ℝ := 2 + √3
lemma rr_pos : 0 < rr := by unfold rr; positivity

/-- the certificate, multiplied by `L`; `T = 3 t L` -/
structure Cert (L T : ℝ) where
  hL : 0 < L
  (pA pB pC pD p1 pq pS pδ k1 km kq c : ℝ[X])
  (b1 bq : ℝ)
  M : ℕ
  (κ1 κm κq : ℕ → ℝ)
  idA : ∀ (Q : Type) [CommRing Q] [Algebra ℝ Q] (z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q), z₁ * w₁ = 1 → z₂ * w₂ = 1 → z₃ * w₃ = 1 → z₄ * w₄ = algebraMap ℝ Q rr →
    z₁ + z₂ + z₃ + z₄ = 0 → w₁ + w₂ + w₃ + w₄ = 0 →
    aeval ((z₁ + z₂) * (w₁ + w₂)) pA + aeval ((z₁ + z₃) * (w₁ + w₃)) pA + aeval ((z₂ + z₃) * (w₂ + w₃)) pA = algebraMap ℝ Q T
  idB : ∀ (Q : Type) [CommRing Q] [Algebra ℝ Q] (z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q), z₁ * w₁ = algebraMap ℝ Q rr → z₂ * w₂ = algebraMap ℝ Q rr → z₃ * w₃ = algebraMap ℝ Q rr → z₄ * w₄ = 1 →
    z₁ + z₂ + z₃ + z₄ = 0 → w₁ + w₂ + w₃ + w₄ = 0 →
    aeval ((z₁ + z₂) * (w₁ + w₂)) pB + aeval ((z₁ + z₃) * (w₁ + w₃)) pB + aeval ((z₂ + z₃) * (w₂ + w₃)) pB = algebraMap ℝ Q T
  id1 : ∀ (Q : Type) [CommRing Q] [Algebra ℝ Q] (z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q), z₁ * w₁ = 1 → z₂ * w₂ = 1 → z₃ * w₃ = 1 → z₄ * w₄ = 1 →
    z₁ + z₂ + z₃ + z₄ = 0 → w₁ + w₂ + w₃ + w₄ = 0 →
    aeval ((z₁ + z₂) * (w₁ + w₂)) p1 + aeval ((z₁ + z₃) * (w₁ + w₃)) p1 + aeval ((z₁ + z₄) * (w₁ + w₄)) p1
      + aeval ((z₁ + z₂) * (w₁ + w₂)) (c ^ 2) * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ1 m / 2) * RemM 1 (algebraMap ℝ Q (1 / 2)) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m
      + aeval ((z₁ + z₃) * (w₁ + w₃)) (c ^ 2) * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ1 m / 2) * RemM 1 (algebraMap ℝ Q (1 / 2)) z₁ z₃ z₂ z₄ w₁ w₃ w₂ w₄ m
      + aeval ((z₁ + z₄) * (w₁ + w₄)) (c ^ 2) * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ1 m / 2) * RemM 1 (algebraMap ℝ Q (1 / 2)) z₁ z₄ z₂ z₃ w₁ w₄ w₂ w₃ m
      = algebraMap ℝ Q T
  idq : ∀ (Q : Type) [CommRing Q] [Algebra ℝ Q] (z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q), z₁ * w₁ = algebraMap ℝ Q rr → z₂ * w₂ = algebraMap ℝ Q rr → z₃ * w₃ = algebraMap ℝ Q rr →
    z₄ * w₄ = algebraMap ℝ Q rr → z₁ + z₂ + z₃ + z₄ = 0 → w₁ + w₂ + w₃ + w₄ = 0 →
    aeval ((z₁ + z₂) * (w₁ + w₂)) pq + aeval ((z₁ + z₃) * (w₁ + w₃)) pq + aeval ((z₁ + z₄) * (w₁ + w₄)) pq
      + aeval ((z₁ + z₂) * (w₁ + w₂)) (c ^ 2) * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κq m / 2) * RemM (algebraMap ℝ Q (1 / rr) ^ 2) (algebraMap ℝ Q (1 / 2)) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m
      + aeval ((z₁ + z₃) * (w₁ + w₃)) (c ^ 2) * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κq m / 2) * RemM (algebraMap ℝ Q (1 / rr) ^ 2) (algebraMap ℝ Q (1 / 2)) z₁ z₃ z₂ z₄ w₁ w₃ w₂ w₄ m
      + aeval ((z₁ + z₄) * (w₁ + w₄)) (c ^ 2) * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κq m / 2) * RemM (algebraMap ℝ Q (1 / rr) ^ 2) (algebraMap ℝ Q (1 / 2)) z₁ z₄ z₂ z₃ w₁ w₄ w₂ w₃ m
      = algebraMap ℝ Q T
  idm : ∀ (Q : Type) [CommRing Q] [Algebra ℝ Q] (z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Q), z₁ * w₁ = 1 → z₂ * w₂ = 1 → z₃ * w₃ = algebraMap ℝ Q rr → z₄ * w₄ = algebraMap ℝ Q rr →
    z₁ + z₂ + z₃ + z₄ = 0 → w₁ + w₂ + w₃ + w₄ = 0 →
    aeval ((z₁ + z₂) * (w₁ + w₂)) pC + aeval ((z₁ + z₃) * (w₁ + w₃)) pS + aeval ((z₁ + z₄) * (w₁ + w₄)) pS
      - algebraMap ℝ Q (1 / 4) * aeval ((z₁ + z₃) * (w₁ + w₃)) pδ * ((w₁ * z₃ - z₁ * w₃) * (w₂ * z₄ - z₂ * w₄))
      - algebraMap ℝ Q (1 / 4) * aeval ((z₁ + z₄) * (w₁ + w₄)) pδ * ((w₁ * z₄ - z₁ * w₄) * (w₂ * z₃ - z₂ * w₃))
      + aeval ((z₁ + z₂) * (w₁ + w₂)) (c ^ 2) * ∑ m ∈ Finset.range M, algebraMap ℝ Q (κm m / 2) * RemM (algebraMap ℝ Q (1 / rr)) (algebraMap ℝ Q (1 / 2)) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m
      = algebraMap ℝ Q T
  hk1 : k1 = ∑ m ∈ Finset.range M, C (κ1 m) * ((1 - C (1 / 4) * X) * (1 - C (1 / 4) * X)) ^ m
  hkm : km = ∑ m ∈ Finset.range M, C (κm m) * ((1 - C (1 / 4) * X) * (1 - C (1 / (4 * rr)) * X)) ^ m
  hkq : kq = ∑ m ∈ Finset.range M, C (κq m) * ((1 - C (1 / (4 * rr)) * X) * (1 - C (1 / (4 * rr)) * X)) ^ m
  posK : ∀ m x y, 0 ≤ κ1 m * x ^ 2 + 2 * κm m * (x * y) + κq m * y ^ 2
  posM : ∀ τ x y z : ℝ, 0 ≤ τ → (x ≠ 0 → τ ≤ 4001 / 1000) → (y ≠ 0 → τ ≤ 14929 / 1000) → (z ≠ 0 → 868 / 1000 ≤ τ ∧ τ ≤ 8596 / 1000) →
    0 ≤ (p1 - c ^ 2 * k1).eval τ * x ^ 2 + (pq - c ^ 2 * kq).eval τ * y ^ 2 + pS.eval τ * z ^ 2 + 2 * (pC - c ^ 2 * km).eval τ * (x * y) + 2 * pA.eval τ * (x * z) + 2 * pB.eval τ * (y * z)
  posδ : ∀ τ : ℝ, 868 / 1000 ≤ τ → τ ≤ 8596 / 1000 → 0 ≤ pδ.eval τ
  c0 : c.eval 0 = 1
  c1 : c.eval 1 = 0
  cr : c.eval rr = 0
  w1 : 2 * (2 * p1.eval 1 + 2 * pC.eval 1 + 4 * pA.eval 1) = L
  wq : 2 * (2 * pC.eval rr + 2 * pq.eval rr + 4 * pB.eval rr) = L
  w3 : 2 * (2 * (2 * pA.eval 1 + 2 * pB.eval 1 + 4 * pS.eval 1) + (2 * p1.eval rr + 2 * pC.eval rr + 4 * pA.eval rr)) = 3 * L
  w4 : 2 * ((2 * pC.eval 1 + 2 * pq.eval 1 + 4 * pB.eval 1) + 2 * (2 * pA.eval rr + 2 * pB.eval rr + 4 * pS.eval rr)) = 3 * L
  g1 : 2 * (2 * p1.eval 1 + 2 * pC.eval 1 + 4 * pA.eval 1) + 2 * (2 * pC.eval 1 + 2 * pq.eval 1 + 4 * pB.eval 1)
    + 4 * (2 * pA.eval 1 + 2 * pB.eval 1 + 4 * pS.eval 1) + 2 * b1 = 12 * L - 94 * T
  gq : 2 * (2 * p1.eval rr + 2 * pC.eval rr + 4 * pA.eval rr) + 2 * (2 * pC.eval rr + 2 * pq.eval rr + 4 * pB.eval rr)
    + 4 * (2 * pA.eval rr + 2 * pB.eval rr + 4 * pS.eval rr) + 2 * bq = 12 * L - 94 * T
  posY : ∀ x y : ℝ, 0 ≤ (1128 * T - 96 * L) + 2 * b1 * x + 2 * bq * y + ((p1 - k1).eval 0 * x ^ 2 + (pq - kq).eval 0 * y ^ 2 + 2 * (pC - km).eval 0 * (x * y))

namespace ZP

/-- evaluation at a point of `ℤ[√3]` -/
def pev (z : Z3) : List Z3 → Z3
  | [] => (0, 0)
  | a :: p => zadd a (zmul z (pev z p))
lemma ev_pev (z : Z3) : ∀ p : List Z3, ev (pev z p) = (P p).eval (ev z)
  | [] => by simp [pev, P, ev_zero]
  | a :: p => by simp only [pev, ev_add, ev_mul, ev_pev z p, P, eval_add, eval_mul, eval_C, eval_X]
def zeq (a b : Z3) : Bool := decide (a.1 = b.1) && decide (a.2 = b.2)
lemma zeq_ev {a b : Z3} (h : zeq a b = true) : ev a = ev b := by
  simp only [zeq, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [show a = b from Prod.ext h.1 h.2]
end ZP

/-- the raw data -/
structure Raw where
  (L T : ℤ)
  (hA hB hC hD g1 gq gS dl k1 km kq c1 cq cm : List Z3)
  (b1 bq : Z3)
  M : ℕ

namespace Raw
variable (R : Raw)

def Du : List Z3 := pcomp (3, 1) (1, 0) R.hD
def du : List Z3 := pcomp (3, 1) (1, 0) R.dl
/-- the coefficients `κ_m = -2 e_m`, `m ≥ 1` -/
def kap (l : List Z3) : List Z3 := match psmul (-2, 0) (evs l) with
  | [] => []
  | _ :: t => (0, 0) :: t

def ckS : Bool := peq (psmul (4, 0) R.gS) (padd (psmul (4, 0) R.hD) (pmul [(-4, -2), (6, 2), (-1, 0)] R.dl))
def ckC : Bool := peq (padd R.hC (mir R.Du)) [(R.T, 0)]
def ckA : Bool := peq (tri (-1, 1) (pcomp (2, 0) (1, 0) R.hA)) [(R.T, 0)]
def ckB : Bool := peq (tri (-1, -1) (pcomp (4, 2) (2, 1) R.hB)) [(R.T, 0)]
def ck1 : Bool := peq (pcomp (2, 0) (2, 0) R.g1) (chb R.c1) && zeq (alt R.c1) (R.T, 0) && decide (R.c1.length ≤ 2 * R.M)
def ckq : Bool := peq (pcomp (4, 2) (4, 2) R.gq) (chb R.cq) && zeq (alt R.cq) (R.T, 0) && decide (R.cq.length ≤ 2 * R.M)
def ckm : Bool := peq (psmul (2, 0) (chb (evs R.cm))) (pcomp (4, 2) (4, 2) (padd (psmul (2, 0) (evs R.Du)) (pmul [(8, 4), (-1, 0)] (evs R.du)))) && decide ((evs R.cm).length ≤ R.M)
def ckK : Bool := peq (pcomp (0, 0) (4, 0) R.k1) (pows (pmul [(1, 0), (-1, 0)] [(1, 0), (-1, 0)]) (kap R.c1) [(1, 0)])
  && peq (pcomp (0, 0) (4, 0) R.km) (pows (pmul [(1, 0), (-1, 0)] [(1, 0), (-2, 1)]) (kap R.cm) [(1, 0)])
  && peq (pcomp (0, 0) (4, 0) R.kq) (pows (pmul [(1, 0), (-2, 1)] [(1, 0), (-2, 1)]) (kap R.cq) [(1, 0)])
  && decide ((kap R.c1).length ≤ R.M) && decide ((kap R.cq).length ≤ R.M) && decide ((kap R.cm).length ≤ R.M)
def psdL : List Z3 → List Z3 → List Z3 → Bool
  | [], [], [] => true
  | a :: A, b :: B, c :: C => znn a && znn b && znn (zadd (zmul a b) (zneg (zmul c c))) && psdL A B C
  | _, _, _ => false
def ckP : Bool := psdL (kap R.c1) (kap R.cq) (kap R.cm)
/-- the entries of `G(z) (2,2,4)` -/
def row (z : Z3) (a b c : List Z3) : Z3 := zadd (zadd (zmul (2, 0) (pev z a)) (zmul (2, 0) (pev z b))) (zmul (4, 0) (pev z c))
def ckw : Bool :=
  zeq (zmul (2, 0) (row (1, 0) R.g1 R.hC R.hA)) (R.L, 0) && zeq (zmul (2, 0) (row (2, 1) R.hC R.gq R.hB)) (R.L, 0)
  && zeq (zmul (2, 0) (zadd (zmul (2, 0) (row (1, 0) R.hA R.hB R.gS)) (row (2, 1) R.g1 R.hC R.hA))) (3 * R.L, 0)
  && zeq (zmul (2, 0) (zadd (row (1, 0) R.hC R.gq R.hB) (zmul (2, 0) (row (2, 1) R.hA R.hB R.gS)))) (3 * R.L, 0)
  && zeq (zadd (zadd (zadd (zmul (2, 0) (row (1, 0) R.g1 R.hC R.hA)) (zmul (2, 0) (row (1, 0) R.hC R.gq R.hB))) (zmul (4, 0) (row (1, 0) R.hA R.hB R.gS))) (zmul (2, 0) R.b1)) (12 * R.L - 94 * R.T, 0)
  && zeq (zadd (zadd (zadd (zmul (2, 0) (row (2, 1) R.g1 R.hC R.hA)) (zmul (2, 0) (row (2, 1) R.hC R.gq R.hB))) (zmul (4, 0) (row (2, 1) R.hA R.hB R.gS))) (zmul (2, 0) R.bq)) (12 * R.L - 94 * R.T, 0)
def h11 : Z3 := zadd (pev (0, 0) R.g1) (zneg (pev (0, 0) R.k1))
def hqq : Z3 := zadd (pev (0, 0) R.gq) (zneg (pev (0, 0) R.kq))
def h1q : Z3 := zadd (pev (0, 0) R.hC) (zneg (pev (0, 0) R.km))
def ckY : Bool := zpos R.h11 && znn (zadd (zmul R.h11 R.hqq) (zneg (zmul R.h1q R.h1q)))
  && zeq (zadd (1128 * R.T - 96 * R.L, 0) (zmul (12, 0) (zadd R.b1 R.bq))) (0, 0)
  && zeq (zadd R.b1 (zmul (12, 0) (zadd R.h11 R.h1q))) (0, 0) && zeq (zadd R.bq (zmul (12, 0) (zadd R.h1q R.hqq))) (0, 0)

/-- the quadratic form of the matrix, without cut-off -/
noncomputable def GM : Mat := ⟨R.g1, R.gq, R.gS, R.hC, R.hA, R.hB⟩
noncomputable def KM : Mat := ⟨R.k1, R.kq, [], R.km, [], []⟩

/-- all checks -/
structure Valid : Prop where
  L0 : decide (0 < R.L) = true
  S : R.ckS = true
  C : R.ckC = true
  A : R.ckA = true
  B : R.ckB = true
  o1 : R.ck1 = true
  oq : R.ckq = true
  m : R.ckm = true
  K : R.ckK = true
  P : R.ckP = true
  w : R.ckw = true
  Y : R.ckY = true
  pos : ∀ τ x y z : ℝ, 0 ≤ τ → (x ≠ 0 → τ ≤ 4001 / 1000) → (y ≠ 0 → τ ≤ 14929 / 1000) → (z ≠ 0 → 868 / 1000 ≤ τ ∧ τ ≤ 8596 / 1000) →
    (∀ x y : ℝ, 0 ≤ R.KM.form τ x y 0) → 0 ≤ R.GM.form τ x y z - (pv cut.cl τ / cut.Lc) ^ 2 * R.KM.form τ x y 0
  posδ : ∀ τ : ℝ, 868 / 1000 ≤ τ → τ ≤ 8596 / 1000 → 0 ≤ pv R.dl τ

end Raw
end Dodecagonal
