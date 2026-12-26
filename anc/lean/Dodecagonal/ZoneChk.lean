import Dodecagonal.ZPoly

/-! # Positivity of `G - p K` on an interval

`p = c²` is the polynomial cut-off, `K ≥ 0`. On an interval we bound `|c|` by a linear function `s` and check `G - s² K ≥ 0`.
At the points where `G` is singular the double zero is divided out first. -/

namespace Dodecagonal
namespace ZP
open Polynomial

/-- division by `X - z` with remainder -/
def pdiv (z : Z3) : List Z3 → Z3 × List Z3
  | [] => ((0, 0), [])
  | a :: p => match pdiv z p with
    | (r, q) => (zadd a (zmul z r), r :: q)

lemma pdiv_spec (z : Z3) (x : ℝ) : ∀ p : List Z3, pv p x = ev (pdiv z p).1 + (x - ev z) * pv (pdiv z p).2 x
  | [] => by simp [pdiv, pv_nil, ev_zero]
  | a :: p => by
    have h := pdiv_spec z x p
    have e : pdiv z (a :: p) = (zadd a (zmul z (pdiv z p).1), (pdiv z p).1 :: (pdiv z p).2) := rfl
    rw [e, pv_cons, h]; simp only [pv_cons, ev_add, ev_mul]; ring

def isz (a : Z3) : Bool := decide (a.1 = 0) && decide (a.2 = 0)
lemma isz_ev {a : Z3} (h : isz a = true) : ev a = 0 := by
  simp only [isz, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [ev, h.1, h.2]

def zeros : ℕ → List Z3
  | 0 => []
  | n + 1 => (0, 0) :: zeros n
lemma pv_zeros (x : ℝ) : ∀ n, pv (zeros n) x = 0
  | 0 => pv_nil x
  | n + 1 => by rw [zeros, pv_cons, pv_zeros x n, ev_zero]; ring
def pad (N : ℕ) (p : List Z3) : List Z3 := padd p (zeros N)
lemma pv_pad (N : ℕ) (p : List Z3) (x : ℝ) : pv (pad N p) x = pv p x := by rw [pad, pv_add, pv_zeros, add_zero]

/-- a symmetric `3 × 3` matrix polynomial `[[a,d,e],[d,b,f],[e,f,c]]` -/
structure Mat where
  (a b c d e f : List Z3)

namespace Mat
/-- the quadratic form -/
noncomputable def form (M : Mat) (τ x y z : ℝ) : ℝ :=
  pv M.a τ * x ^ 2 + pv M.b τ * y ^ 2 + pv M.c τ * z ^ 2 + 2 * pv M.d τ * (x * y) + 2 * pv M.e τ * (x * z) + 2 * pv M.f τ * (y * z)
/-- `c G - s K` -/
def comb (c : Z3) (s : List Z3) (G K : Mat) : Mat :=
  let g := fun p k => padd (psmul c p) (psmul (-1, 0) (pmul s k))
  ⟨g G.a K.a, g G.b K.b, g G.c K.c, g G.d K.d, g G.e K.e, g G.f K.f⟩
lemma form_comb (c : Z3) (s : List Z3) (G K : Mat) (τ x y z : ℝ) : (comb c s G K).form τ x y z = ev c * G.form τ x y z - pv s τ * K.form τ x y z := by
  simp only [form, comb, pv_add, pv_smul, pv_mul, ev_int]; push_cast; ring
/-- the substitution `(X, w₂ X + Y, w₃ X + Z)` -/
def cong (w₂ w₃ : Z3) (M : Mat) : Mat :=
  ⟨padd M.a (padd (padd (psmul (zmul w₂ w₂) M.b) (psmul (zmul w₃ w₃) M.c)) (psmul (2, 0) (padd (psmul w₂ M.d) (padd (psmul w₃ M.e) (psmul (zmul w₂ w₃) M.f))))),
    M.b, M.c, padd M.d (padd (psmul w₂ M.b) (psmul w₃ M.f)), padd M.e (padd (psmul w₂ M.f) (psmul w₃ M.c)), M.f⟩
lemma form_cong (w₂ w₃ : Z3) (M : Mat) (τ x y z : ℝ) : (cong w₂ w₃ M).form τ x y z = M.form τ x (ev w₂ * x + y) (ev w₃ * x + z) := by
  simp only [form, cong, pv_add, pv_smul, ev_mul, ev_int]; push_cast; ring
def padM (N : ℕ) (M : Mat) : Mat := ⟨pad N M.a, pad N M.b, pad N M.c, pad N M.d, pad N M.e, pad N M.f⟩
lemma form_pad (N : ℕ) (M : Mat) (τ x y z : ℝ) : (padM N M).form τ x y z = M.form τ x y z := by
  simp only [form, padM, pv_pad]
def chk (l u m : ℤ) (M : Mat) : Bool := mat3 l u m M.a M.b M.c M.d M.e M.f
lemma chk_sound {l u m : ℤ} {M : Mat} (h : chk l u m M = true) {τ : ℝ} (h1 : (l : ℝ) ≤ m * τ) (h2 : m * τ ≤ u) (x y z : ℝ) : 0 ≤ M.form τ x y z :=
  mat3_sound h h1 h2 x y z
/-- divide the first row and column by `X - z` -/
def red (z : Z3) (M : Mat) : Bool × Mat :=
  match pdiv z M.a with
  | (r, a₁) => match pdiv z a₁ with
    | (r₁, a₂) => match pdiv z M.d with
      | (r₂, d₁) => match pdiv z M.e with
        | (r₃, e₁) => (isz r && isz r₁ && isz r₂ && isz r₃, ⟨a₂, M.b, M.c, d₁, e₁, M.f⟩)
lemma form_red {z : Z3} {M : Mat} (h : (red z M).1 = true) (τ x y t : ℝ) : M.form τ x y t = (red z M).2.form τ ((τ - ev z) * x) y t := by
  have e : red z M = (isz (pdiv z M.a).1 && isz (pdiv z (pdiv z M.a).2).1 && isz (pdiv z M.d).1 && isz (pdiv z M.e).1,
    ⟨(pdiv z (pdiv z M.a).2).2, M.b, M.c, (pdiv z M.d).2, (pdiv z M.e).2, M.f⟩) := rfl
  rw [e] at h ⊢
  simp only [Bool.and_eq_true] at h
  have h1 := pdiv_spec z τ M.a
  have h2 := pdiv_spec z τ (pdiv z M.a).2
  have h3 := pdiv_spec z τ M.d
  have h4 := pdiv_spec z τ M.e
  rw [isz_ev h.1.1.1] at h1
  rw [isz_ev h.1.1.2] at h2
  rw [isz_ev h.1.2] at h3
  rw [isz_ev h.2] at h4
  simp only [form]
  rw [h1, h2, h3, h4]; ring
end Mat

/-- `|c| ≤ S / sd` on the interval, `c = cl / Lc` -/
def bndc (l u m : ℤ) (cl : List Z3) (Lc sn sd : ℤ) : Bool :=
  scal l u m (padd [(Int.mul sn Lc, 0)] (psmul (Int.neg sd, 0) cl)) && scal l u m (padd [(Int.mul sn Lc, 0)] (psmul (sd, 0) cl))
lemma bndc_sound {l u m : ℤ} {cl : List Z3} {Lc sn sd : ℤ} (h : bndc l u m cl Lc sn sd = true) {τ : ℝ} (h1 : (l : ℝ) ≤ m * τ) (h2 : m * τ ≤ u) :
    (sd * pv cl τ) ^ 2 ≤ ((sn : ℝ) * Lc) ^ 2 := by
  simp only [bndc, Bool.and_eq_true] at h
  have a := scal_sound h.1 h1 h2
  have b := scal_sound h.2 h1 h2
  have e : ((Int.neg sd : ℤ) : ℝ) = -(sd : ℝ) := by exact_mod_cast rfl
  have e2 : ((Int.mul sn Lc : ℤ) : ℝ) = (sn : ℝ) * Lc := by rw [Int.mul_def]; push_cast; ring
  simp only [pv_add, pv_smul, pv_cons, pv_nil, ev_int, mul_zero, add_zero, e, e2] at a b
  exact sq_le_sq' (by linarith) (by linarith)

/-- the data of the cut-off -/
structure Cut where
  cl : List Z3
  Lc : ℤ

/-- ordinary interval -/
def zplain (N : ℕ) (cu : Cut) (l u m sn sd : ℤ) (G K : Mat) : Bool :=
  decide (0 < sd) && decide (0 < cu.Lc) && bndc l u m cu.cl cu.Lc sn sd && ((Mat.comb (Int.mul sd sd, 0) [(Int.mul sn sn, 0)] G K).padM N).chk l u m

theorem zplain_sound {N : ℕ} {cu : Cut} {l u m sn sd : ℤ} {G K : Mat} (h : zplain N cu l u m sn sd G K = true) {τ : ℝ} (h1 : (l : ℝ) ≤ m * τ) (h2 : m * τ ≤ u)
    (x y z : ℝ) (hK : 0 ≤ K.form τ x y z) : 0 ≤ G.form τ x y z - (pv cu.cl τ / cu.Lc) ^ 2 * K.form τ x y z := by
  simp only [zplain, Bool.and_eq_true, decide_eq_true_eq] at h
  have a := Mat.chk_sound h.2 h1 h2 x y z
  have b := bndc_sound h.1.2 h1 h2
  rw [Mat.form_pad, Mat.form_comb, ev_int, pv_cons, pv_nil, ev_int, Int.mul_def, Int.mul_def] at a
  push_cast at a
  have h3 : (0 : ℝ) < sd := by exact_mod_cast h.1.1.1
  have h4 : (0 : ℝ) < cu.Lc := by exact_mod_cast h.1.1.2
  have h5 : (pv cu.cl τ / cu.Lc) ^ 2 * (sd * sd) ≤ sn * sn := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h6 := mul_le_mul_of_nonneg_right h5 hK
  have h7 : 0 ≤ (sd * sd : ℝ) * (G.form τ x y z - (pv cu.cl τ / cu.Lc) ^ 2 * K.form τ x y z) := by nlinarith
  exact nonneg_of_mul_nonneg_right h7 (by positivity)

/-- interval around a point `z₀` where `G` has the kernel vector `(1, w₂, w₃)`; `pz`: the cut-off vanishes at `z₀` -/
def zspec (N : ℕ) (cu : Cut) (pz : Bool) (z₀ w₂ w₃ : Z3) (l u m sn sd : ℤ) (G K : Mat) : Bool :=
  decide (0 < sd) && decide (0 < cu.Lc) &&
  (match pz with
   | true => match pdiv z₀ cu.cl with
     | (r, q) => isz r && bndc l u m q cu.Lc sn sd &&
       (match pmul [zneg z₀, (1, 0)] [zneg z₀, (1, 0)] with
        | s => match Mat.red z₀ (Mat.cong w₂ w₃ (Mat.comb (Int.mul sd sd, 0) (psmul (Int.mul sn sn, 0) s) G K)) with
          | (ok, M) => ok && (M.padM N).chk l u m)
   | false => bndc l u m cu.cl cu.Lc sn sd &&
       (match Mat.red z₀ (Mat.cong w₂ w₃ (Mat.comb (Int.mul sd sd, 0) [(Int.mul sn sn, 0)] G K)) with
          | (ok, M) => ok && (M.padM N).chk l u m))

theorem zspec_sound {N : ℕ} {cu : Cut} {pz : Bool} {z₀ w₂ w₃ : Z3} {l u m sn sd : ℤ} {G K : Mat} (h : zspec N cu pz z₀ w₂ w₃ l u m sn sd G K = true)
    {τ : ℝ} (h1 : (l : ℝ) ≤ m * τ) (h2 : m * τ ≤ u) (x y z : ℝ) (hK : 0 ≤ K.form τ x y z) :
    0 ≤ G.form τ x y z - (pv cu.cl τ / cu.Lc) ^ 2 * K.form τ x y z := by
  have key : ∀ (s : List Z3), (Mat.red z₀ (Mat.cong w₂ w₃ (Mat.comb (Int.mul sd sd, 0) s G K))).1 = true →
      ((Mat.red z₀ (Mat.cong w₂ w₃ (Mat.comb (Int.mul sd sd, 0) s G K))).2.padM N).chk l u m = true →
      0 ≤ (sd * sd : ℝ) * G.form τ x y z - pv s τ * K.form τ x y z := by
    intro s hr hc
    have a := Mat.chk_sound hc h1 h2 ((τ - ev z₀) * x) (y - ev w₂ * x) (z - ev w₃ * x)
    rw [Mat.form_pad, ← Mat.form_red hr, Mat.form_cong, Mat.form_comb, ev_int, Int.mul_def] at a
    push_cast at a
    simpa using a
  unfold zspec at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have h3 : (0 : ℝ) < sd := by exact_mod_cast h.1.1
  have h4 : (0 : ℝ) < cu.Lc := by exact_mod_cast h.1.2
  have fin : ∀ S : ℝ, (sd * pv cu.cl τ) ^ 2 ≤ S * cu.Lc ^ 2 → 0 ≤ (sd * sd : ℝ) * G.form τ x y z - S * K.form τ x y z →
      0 ≤ G.form τ x y z - (pv cu.cl τ / cu.Lc) ^ 2 * K.form τ x y z := by
    intro S hS hh
    have h5 : (pv cu.cl τ / cu.Lc) ^ 2 * (sd * sd) ≤ S := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 hK
    have h7 : 0 ≤ (sd * sd : ℝ) * (G.form τ x y z - (pv cu.cl τ / cu.Lc) ^ 2 * K.form τ x y z) := by nlinarith
    exact nonneg_of_mul_nonneg_right h7 (by positivity)
  cases pz with
  | true =>
    have h' := h.2
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := h'
    refine fin (((sn * sn : ℤ) : ℝ) * (τ - ev z₀) ^ 2) ?_ ?_
    · have b := bndc_sound c2 h1 h2
      have e := pdiv_spec z₀ τ cu.cl
      rw [isz_ev c1, zero_add] at e
      rw [e]
      have := mul_le_mul_of_nonneg_right b (sq_nonneg (τ - ev z₀))
      push_cast; nlinarith
    · have := key _ c3 c4
      rw [pv_smul, pv_mul, ev_int, Int.mul_def] at this
      simp only [pv_cons, pv_nil, ev_neg, ev_int] at this
      push_cast at this ⊢
      have e : (sn * sn : ℝ) * ((-ev z₀ + τ * (1 + τ * 0)) * (-ev z₀ + τ * (1 + τ * 0))) = sn * sn * (τ - ev z₀) ^ 2 := by ring
      rwa [e] at this
  | false =>
    have h' := h.2
    simp only [Bool.and_eq_true] at h'
    obtain ⟨c2, c3, c4⟩ := h'
    refine fin (((sn * sn : ℤ) : ℝ)) ?_ ?_
    · have b := bndc_sound c2 h1 h2
      push_cast; nlinarith
    · have := key _ c3 c4
      rw [pv_cons, pv_nil, ev_int, Int.mul_def, mul_zero, add_zero] at this
      exact this

/-- interval `[0, u/m]` where `G - K` has the kernel vector `(1,1)` at `0`; the cut-off is at most `1 - κ τ` -/
def zzero (N : ℕ) (cu : Cut) (u m κ : ℤ) (a b d ka kb kd : List Z3) : Bool :=
  decide (0 < cu.Lc) && scal 0 u m (padd [(cu.Lc, 0), (Int.neg (Int.mul κ cu.Lc), 0)] (psmul (-1, 0) cu.cl))
    && scal 0 u m (padd [(cu.Lc, 0), (Int.neg (Int.mul κ cu.Lc), 0)] cu.cl) &&
  (match pmul [(1, 0), (Int.neg κ, 0)] [(1, 0), (Int.neg κ, 0)] with
   | s => match Mat.cong (1, 0) (0, 0) (Mat.comb (1, 0) s ⟨a, b, [(1, 0)], d, [], []⟩ ⟨ka, kb, [], kd, [], []⟩) with
     | M => match pdiv (0, 0) M.a with
       | (r, a₁) => match pdiv (0, 0) M.d with
         | (r₁, d₁) => isz r && isz r₁ && Mat.chk 0 u m (Mat.padM N ⟨psmul (u, 0) a₁, psmul (m, 0) M.b, M.c, psmul (u, 0) d₁, [], []⟩) && Mat.chk 0 u m (Mat.padM N ⟨[(1, 0)], M.b, [(1, 0)], [], [], []⟩))

theorem zzero_sound {N : ℕ} {cu : Cut} {u m κ : ℤ} {a b d ka kb kd : List Z3} (h : zzero N cu u m κ a b d ka kb kd = true) {τ : ℝ} (h1 : 0 ≤ τ) (h2 : m * τ ≤ u)
    (x y : ℝ) (hK : 0 ≤ (Mat.mk ka kb [] kd [] []).form τ x y 0) :
    0 ≤ (Mat.mk a b [(1, 0)] d [] []).form τ x y 0 - (pv cu.cl τ / cu.Lc) ^ 2 * (Mat.mk ka kb [] kd [] []).form τ x y 0 := by
  rw [zzero] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, ⟨⟨h6, h7⟩, h8⟩, h9⟩ := h
  generalize hM : Mat.cong (1, 0) (0, 0) (Mat.comb (1, 0) (pmul [(1, 0), (Int.neg κ, 0)] [(1, 0), (Int.neg κ, 0)]) ⟨a, b, [(1, 0)], d, [], []⟩ ⟨ka, kb, [], kd, [], []⟩) = M at h6 h7 h8 h9
  have hm : (0 : ℝ) < m := by
    have : 0 < m := by simp only [Mat.chk, mat3, Bool.and_eq_true, decide_eq_true_eq] at h8; exact h8.1.1
    exact_mod_cast this
  have hL : (0 : ℝ) < cu.Lc := by exact_mod_cast h3
  have h0 : ((0 : ℤ) : ℝ) ≤ m * τ := by push_cast; positivity
  have e0 : ((Int.neg (Int.mul κ cu.Lc) : ℤ) : ℝ) = -((κ : ℝ) * cu.Lc) := by
    have : Int.neg (Int.mul κ cu.Lc) = -(κ * cu.Lc) := rfl
    rw [this]; push_cast; ring
  have e1 : ((Int.neg κ : ℤ) : ℝ) = -(κ : ℝ) := by
    have : Int.neg κ = -κ := rfl
    rw [this]; push_cast; ring
  have a4 := scal_sound h4 h0 h2
  have a5 := scal_sound h5 h0 h2
  simp only [pv_add, pv_smul, pv_cons, pv_nil, ev_int, e0] at a4 a5
  push_cast at a4 a5
  have b1 : (pv cu.cl τ / cu.Lc) ^ 2 ≤ (1 - κ * τ) ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity), ← mul_pow]
    exact sq_le_sq' (by nlinarith) (by nlinarith)
  -- the reduced form
  have c1 := pdiv_spec (0, 0) τ M.a
  have c2 := pdiv_spec (0, 0) τ M.d
  rw [isz_ev h6, ev_zero, sub_zero, zero_add] at c1
  rw [isz_ev h7, ev_zero, sub_zero, zero_add] at c2
  have f1 : ∀ X Y : ℝ, M.form τ X Y 0 = (Mat.mk a b [(1, 0)] d [] []).form τ X (X + Y) 0 - (1 - κ * τ) ^ 2 * (Mat.mk ka kb [] kd [] []).form τ X (X + Y) 0 := by
    intro X Y
    rw [← hM, Mat.form_cong, Mat.form_comb, pv_mul]
    simp only [pv_cons, pv_nil, ev_int, e1]
    push_cast
    rw [one_mul, zero_mul, zero_add, one_mul]; ring
  have f2 : 0 ≤ M.form τ x (y - x) 0 := by
    have g1 := Mat.chk_sound h8 h0 h2 x (y - x) 0
    have g2 := Mat.chk_sound h9 h0 h2 0 1 0
    rw [Mat.form_pad] at g1 g2
    simp only [Mat.form, pv_smul, ev_int, pv_nil, pv_cons] at g1 g2
    simp only [Mat.form]
    rw [c1, c2]
    have hb : 0 ≤ pv M.b τ := by linarith
    have hu : (0 : ℝ) < u := by
      have : 0 < u := by simp only [Mat.chk, mat3, Bool.and_eq_true, decide_eq_true_eq] at h8; exact h8.1.2
      exact_mod_cast this
    have g3 := mul_nonneg h1 g1
    have g4 : 0 ≤ (u - m * τ) * (pv M.b τ * (y - x) ^ 2) := mul_nonneg (by linarith) (by positivity)
    have g5 : 0 ≤ (u : ℝ) * (τ * pv (pdiv (0, 0) M.a).2 τ * x ^ 2 + pv M.b τ * (y - x) ^ 2 + pv M.c τ * 0 ^ 2 + 2 * (τ * pv (pdiv (0, 0) M.d).2 τ) * (x * (y - x))
      + 2 * pv M.e τ * (x * 0) + 2 * pv M.f τ * ((y - x) * 0)) := by linarith
    exact nonneg_of_mul_nonneg_right g5 hu
  rw [f1, add_sub_cancel] at f2
  have b2 := mul_le_mul_of_nonneg_right b1 hK
  linarith

end ZP
end Dodecagonal

namespace Dodecagonal
namespace ZP

/-- the cut-off `∏ (1 - τ/τ*) (1 - τ/16)^5` -/
def cut : Cut := ⟨[(37748736, 0), (-559153152, 182452224), (3295182848, -1618345984), (-9915443200, 5449564160), (16540675904, -9398545408), (-16034535236, 9205940320), (9275588266, -5343732734), (-3251008370, 1875227233), (694657897, -400879541), (-90591719, 52290148), (7211050, -4162670), (-341794, 197315), (8867, -5119), (-97, 56)], 37748736⟩

/-- division of `δ` by `(τ-z₁)² (τ-z₂)²` -/
def red4 (z₁ z₂ : Z3) (p : List Z3) : Bool × List Z3 :=
  match pdiv z₁ p with
  | (a, p₁) => match pdiv z₁ p₁ with
    | (b, p₂) => match pdiv z₂ p₂ with
      | (c, p₃) => match pdiv z₂ p₃ with
        | (d, p₄) => (isz a && isz b && isz c && isz d, p₄)
lemma red4_nonneg {z₁ z₂ : Z3} {p : List Z3} (h : (red4 z₁ z₂ p).1 = true) {x : ℝ} (h2 : 0 ≤ pv (red4 z₁ z₂ p).2 x) : 0 ≤ pv p x := by
  have e : red4 z₁ z₂ p = (isz (pdiv z₁ p).1 && isz (pdiv z₁ (pdiv z₁ p).2).1 && isz (pdiv z₂ (pdiv z₁ (pdiv z₁ p).2).2).1
      && isz (pdiv z₂ (pdiv z₂ (pdiv z₁ (pdiv z₁ p).2).2).2).1, (pdiv z₂ (pdiv z₂ (pdiv z₁ (pdiv z₁ p).2).2).2).2) := rfl
  rw [e] at h h2
  simp only [Bool.and_eq_true] at h
  have h1 := pdiv_spec z₁ x p
  have h3 := pdiv_spec z₁ x (pdiv z₁ p).2
  have h4 := pdiv_spec z₂ x (pdiv z₁ (pdiv z₁ p).2).2
  have h5 := pdiv_spec z₂ x (pdiv z₂ (pdiv z₁ (pdiv z₁ p).2).2).2
  rw [isz_ev h.1.1.1] at h1
  rw [isz_ev h.1.1.2] at h3
  rw [isz_ev h.1.2] at h4
  rw [isz_ev h.2] at h5
  rw [h1, h3, h4, h5]
  have : 0 ≤ (x - ev z₁) ^ 2 * (x - ev z₂) ^ 2 * pv (pdiv z₂ (pdiv z₂ (pdiv z₁ (pdiv z₁ p).2).2).2).2 x := by positivity
  linarith

end ZP
end Dodecagonal
