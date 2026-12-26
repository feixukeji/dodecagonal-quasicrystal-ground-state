import Dodecagonal.OneStarData
import Dodecagonal.Checker

/-!
# The single-star polynomial and the kernel check of its certificates
-/

open Complex Finset

namespace Dodecagonal.OneStar

open Checker

/-! ### The polynomials `m₂, m₃, m₄` of a field on one star -/

/-- Second moment of `∑ a_d e^{i d·x}`. -/
noncomputable def m2 (a : Fin 24 → ℂ) : ℂ := ∑ i, a (negI i) * a i
/-- Third moment. -/
noncomputable def m3 (a : Fin 24 → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, if Dvec i + Dvec j + Dvec k = 0 then a i * a j * a k else 0
/-- Fourth moment. -/
noncomputable def m4 (a : Fin 24 → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    if Dvec i + Dvec j + Dvec k + Dvec l = 0 then a i * a j * a k * a l else 0

/-! ### Computation with indices in `ℕ`; the index `24` stands for the constant `1`. -/

/-- Code of the vector `Dvec i`. -/
def codeV (v : IV) : ℕ :=
  (v.1 + 4).toNat + 32 * ((v.2.1 + 4).toNat + 32 * ((v.2.2.1 + 4).toNat + 32 * (v.2.2.2 + 4).toNat))

/-- The codes of the 24 vectors. -/
def codes : List ℕ := (List.finRange 24).map fun i => codeV (Dvec i)

/-- `negI` on `ℕ`, fixing `24`. -/
def negN (i : ℕ) : ℕ := if i < 12 then (i + 6) % 12 else if i < 24 then (i + 6) % 12 + 12 else i

/-- Sorted key of a monomial `a_i a_j a_k a_l`. -/
def key (i j k l : ℕ) : ℕ :=
  let a := min i j; let b := max i j; let c := min k l; let d := max k l
  let a' := min a c; let c' := max a c; let b' := min b d; let d' := max b d
  a' + 25 * (min b' c' + 25 * (max b' c' + 25 * d'))

/-- Value of a key. -/
noncomputable def dec (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  g (n % 25) * (g (n / 25 % 25) * (g (n / 25 / 25 % 25) * g (n / 25 / 25 / 25 % 25)))

lemma min_max_mul (g : ℕ → ℂ) (i j : ℕ) : g (min i j) * g (max i j) = g i * g j := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

lemma dec_key (g : ℕ → ℂ) {i j k l : ℕ} (hi : i < 25) (hj : j < 25) (hk : k < 25) (hl : l < 25) :
    dec g (key i j k l) = g i * g j * (g k * g l) := by
  have aux : ∀ x y z w : ℕ, x < 25 → y < 25 → z < 25 → w < 25 →
      dec g (x + 25 * (y + 25 * (z + 25 * w))) = g x * (g y * (g z * g w)) := by
    intro x y z w hx hy hz hw
    unfold dec
    rw [show (x + 25 * (y + 25 * (z + 25 * w))) % 25 = x by omega,
      show (x + 25 * (y + 25 * (z + 25 * w))) / 25 = y + 25 * (z + 25 * w) by omega,
      show (y + 25 * (z + 25 * w)) % 25 = y by omega,
      show (y + 25 * (z + 25 * w)) / 25 = z + 25 * w by omega,
      show (z + 25 * w) % 25 = z by omega, show (z + 25 * w) / 25 = w by omega,
      Nat.mod_eq_of_lt hw]
  unfold key
  simp only
  rw [aux _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  calc _ = (g (min (min i j) (min k l))) * (g (min (min (max i j) (max k l)) (max (min i j) (min k l)))
        * g (max (min (max i j) (max k l)) (max (min i j) (min k l)))) * g (max (max i j) (max k l)) := by ring
    _ = (g (min (min i j) (min k l)) * g (max (min i j) (min k l))) *
        (g (min (max i j) (max k l)) * g (max (max i j) (max k l))) := by rw [min_max_mul]; ring
    _ = (g (min i j) * g (max i j)) * (g (min k l) * g (max k l)) := by
        rw [min_max_mul, min_max_mul]; ring
    _ = _ := by rw [min_max_mul, min_max_mul]

lemma key_lt {i j k l : ℕ} (hi : i < 25) (hj : j < 25) (hk : k < 25) (hl : l < 25) :
    key i j k l < 2 ^ 19 := by
  unfold key; simp only; norm_num; omega

/-- Terms of `∑_{m, m'} G_{m m'} conj(v_m) v_{m'}`. -/
def rowTerms (p : ℕ × ℕ) : List (ℕ × ℕ) → List ℤ → List (ℕ × ℤ)
  | m :: ms, c :: cs => (key (negN p.1) (negN p.2) m.1 m.2, c) :: rowTerms p ms cs
  | _, _ => []

def gramTerms (all : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (List ℤ) → List (ℕ × ℤ)
  | p :: ps, r :: rs => rowTerms p all r ++ gramTerms all ps rs
  | _, _ => []

/-- Terms of `E |v_m - v_{m'}|²`. -/
def diffTerms (E : ℤ) (d : (ℕ × ℕ) × (ℕ × ℕ)) : List (ℕ × ℤ) :=
  [(key (negN d.1.1) (negN d.1.2) d.1.1 d.1.2, E), (key (negN d.2.1) (negN d.2.2) d.2.1 d.2.2, E),
   (key (negN d.1.1) (negN d.1.2) d.2.1 d.2.2, -E), (key (negN d.2.1) (negN d.2.2) d.1.1 d.1.2, -E)]

/-- Terms of `m₂`, `m₃`, `m₄` with coefficients `c`. -/
def m2Terms (c : ℤ) : List (ℕ × ℤ) := (List.range 24).map fun i => (key (negN i) i 24 24, c)

/-- For a target code `t`, the indices `l` with `codes l = t` (at most one). -/
def findIdx (t : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: ps => if p.1 = t then [p.2] else findIdx t ps

def codeList : List (ℕ × ℕ) := codes.zipIdx

def m3Terms (c : ℤ) : List (ℕ × ℤ) :=
  codeList.flatMap fun p => codeList.flatMap fun r =>
    (findIdx (405900 - (p.1 + r.1)) codeList).map fun k => (key p.2 r.2 k 24, c)

def m4Terms (c : ℤ) : List (ℕ × ℤ) :=
  codeList.flatMap fun p => codeList.flatMap fun r => codeList.flatMap fun s =>
    (findIdx (541200 - (p.1 + r.1 + s.1)) codeList).map fun l => (key p.2 r.2 s.2 l, c)

/-- The full list whose sum is `N (SOS - P_t)`, `t = τ/141`. -/
def allTerms (N E τ : ℤ) (bl : List (List (ℕ × ℕ) × List (List ℤ)))
    (df : List ((ℕ × ℕ) × (ℕ × ℕ))) : List (ℕ × ℤ) :=
  (bl.flatMap fun b => gramTerms b.1 b.1 b.2) ++ df.flatMap (diffTerms E) ++
    (m2Terms (-(N * 12 - 282 * τ * (N / 141))) ++ m3Terms N ++ m4Terms (-(τ * (N / 141)))
      ++ [(key 24 24 24 24, -(3384 * τ * (N / 141) - 96 * N))])

/-- Index bounds, sizes and semidefiniteness of the blocks. -/
def blocksOK (bl : List (List (ℕ × ℕ) × List (List ℤ))) : Bool :=
  bl.all fun b => b.1.all (fun m => decide (m.1 < 25) && decide (m.2 < 25)) &&
    decide (b.2.length = b.1.length) &&
    psd b.1.length (b.2.map fun r => r.map fun x : ℤ => (x : ℚ))

example : 4 * (1 + 32 + 32^2+32^3) * 3 = 405900 := by norm_num
example : 4 * (1 + 32 + 32^2+32^3) * 4 = 541200 := by norm_num


end Dodecagonal.OneStar
