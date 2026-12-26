import Mathlib

/-!
# Two small verified checkers

* `zeroSum`: a radix partition test for the vanishing of a polynomial given as a list of
  (key of a monomial, integer coefficient), used to check polynomial identities by kernel
  evaluation.
* `psd`: exact `LDLᵀ` test of positive semidefiniteness for rational matrices.
-/

namespace Dodecagonal.Checker

/-! ### Radix zero test -/

/-- Entries with even key, keys halved. -/
def evens : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | p :: l => match p with
    | (k, c) => match k % 2 with
      | 0 => (k / 2, c) :: evens l
      | _ => evens l

/-- Entries with odd key, keys halved. -/
def odds : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | p :: l => match p with
    | (k, c) => match k % 2 with
      | 0 => odds l
      | _ => (k / 2, c) :: odds l

/-- Sum of the coefficients. -/
def csum : List (ℕ × ℤ) → ℤ
  | [] => 0
  | p :: l => p.2 + csum l

/-- For every key below `2 ^ n` the coefficients add up to zero. -/
def zeroSum : ℕ → List (ℕ × ℤ) → Bool
  | _, [] => true
  | 0, p :: l => decide (csum (p :: l) = 0) && l.all (fun p => decide (p.1 = 0)) && decide (p.1 = 0)
  | n + 1, p :: l => zeroSum n (evens (p :: l)) && zeroSum n (odds (p :: l))

/-- The value `∑ c f(k)` of a list. -/
noncomputable def val (f : ℕ → ℂ) (l : List (ℕ × ℤ)) : ℂ := (l.map fun p => (p.2 : ℂ) * f p.1).sum

lemma val_nil (f : ℕ → ℂ) : val f [] = 0 := rfl
lemma val_cons (f : ℕ → ℂ) (p : ℕ × ℤ) (l : List (ℕ × ℤ)) :
    val f (p :: l) = p.2 * f p.1 + val f l := by simp [val]
lemma val_append (f : ℕ → ℂ) (l l' : List (ℕ × ℤ)) : val f (l ++ l') = val f l + val f l' := by
  simp [val]

lemma val_split (f : ℕ → ℂ) : ∀ l : List (ℕ × ℤ),
    val f l = val (fun k => f (2 * k)) (evens l) + val (fun k => f (2 * k + 1)) (odds l) := by
  intro l
  induction l with
  | nil => simp [val, evens, odds]
  | cons p l ih =>
    obtain ⟨k, c⟩ := p
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have e : 2 * (k / 2) = k := by omega
      simp only [evens, odds, h, val_cons, ih, e]; ring
    · have e : 2 * (k / 2) + 1 = k := by omega
      simp only [evens, odds, h, val_cons, ih, e]; ring

lemma val_zero_keys (f : ℕ → ℂ) : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, p.1 = 0) →
    val f l = csum l * f 0 := by
  intro l
  induction l with
  | nil => intro _; simp [val, csum]
  | cons p l ih =>
    intro h
    rw [val_cons, ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), h p List.mem_cons_self, csum]
    push_cast; ring

theorem val_eq_zero : ∀ (n : ℕ) (f : ℕ → ℂ) (l : List (ℕ × ℤ)), zeroSum n l = true →
    val f l = 0 := by
  intro n
  induction n with
  | zero =>
    intro f l h
    cases l with
    | nil => rfl
    | cons p l =>
      simp only [zeroSum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      rw [val_zero_keys f _ (by
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact h.2
        · exact h.1.2 q hq), h.1.1]
      simp
  | succ n ih =>
    intro f l h
    cases l with
    | nil => rfl
    | cons p l =>
      simp only [zeroSum, Bool.and_eq_true] at h
      rw [val_split, ih _ _ h.1, ih _ _ h.2, add_zero]

/-! ### Positive semidefiniteness -/

/-- `row · x`. -/
noncomputable def lin (row : List ℚ) (x : List ℝ) : ℝ :=
  (List.zipWith (fun (r : ℚ) z => (r : ℝ) * z) row x).sum

/-- `∑ᵢ xᵢ (Mᵢ · y)`. -/
noncomputable def bil (M : List (List ℚ)) (x y : List ℝ) : ℝ :=
  (List.zipWith (fun row z => z * lin row y) M x).sum

/-- One elimination step: the row `r0 :: rs` becomes `rs - (r0 / d) • row`. -/
def elim (d : ℚ) (row : List ℚ) (r : List ℚ) : List ℚ :=
  match r with
  | [] => []
  | r0 :: rs => List.zipWith (fun a b => a - r0 / d * b) rs row

/-- Exact `LDLᵀ` test (all pivots positive, except that a zero row may be skipped).
`n` is the size. -/
def psd : ℕ → List (List ℚ) → Bool
  | 0, M => decide (M = [])
  | n + 1, [] => false
  | n + 1, [] :: _ => false
  | n + 1, (d :: row) :: rest =>
      decide (row.length = n) && decide (rest.map (fun r => r.headD 0) = row) &&
      rest.all (fun r => decide (r.length = n + 1)) &&
      (if d = 0 then row.all (fun r => decide (r = 0)) && psd n (rest.map List.tail)
       else decide (0 < d) && psd n (rest.map (elim d row)))

lemma lin_cons (r : ℚ) (row : List ℚ) (z : ℝ) (x : List ℝ) :
    lin (r :: row) (z :: x) = r * z + lin row x := by simp [lin]

lemma bil_cons (row : List ℚ) (M : List (List ℚ)) (z : ℝ) (x y : List ℝ) :
    bil (row :: M) (z :: x) y = z * lin row y + bil M x y := by simp [bil]

lemma lin_nil_left (x : List ℝ) : lin [] x = 0 := by simp [lin]
lemma bil_nil_left (x y : List ℝ) : bil [] x y = 0 := by simp [bil]

lemma lin_elim (c : ℚ) : ∀ (rs row : List ℚ) (y : List ℝ), rs.length = y.length →
    row.length = y.length →
    lin (List.zipWith (fun a b => a - c * b) rs row) y = lin rs y - c * lin row y := by
  intro rs
  induction rs with
  | nil => intro row y h1 h2; have : y = [] := by simpa using h1.symm
           subst this; simp [lin]
  | cons r rs ih =>
    intro row y h1 h2
    cases y with
    | nil => simp at h1
    | cons z y =>
      cases row with
      | nil => simp at h2
      | cons a row =>
        rw [List.zipWith_cons_cons, lin_cons, lin_cons, lin_cons, ih row y (by simpa using h1)
          (by simpa using h2)]
        push_cast; ring

/-- Splitting off the first column. -/
lemma bil_split (z : ℝ) (y : List ℝ) : ∀ (rest : List (List ℚ)) (x : List ℝ),
    (∀ r ∈ rest, r.length = y.length + 1) → rest.length = x.length →
    bil rest x (z :: y) = z * lin (rest.map (fun r => r.headD 0)) x
      + bil (rest.map List.tail) x y := by
  intro rest
  induction rest with
  | nil => intro x _ _; simp [bil_nil_left, lin_nil_left]
  | cons r rest ih =>
    intro x h1 h2
    cases x with
    | nil => simp at h2
    | cons w x =>
      have hr := h1 r List.mem_cons_self
      cases r with
      | nil => simp at hr
      | cons r0 rs =>
        rw [bil_cons, ih x (fun r hr => h1 r (List.mem_cons_of_mem _ hr)) (by simpa using h2),
          lin_cons]
        simp only [List.map_cons, List.headD_cons, List.tail_cons, lin_cons, bil_cons]
        ring

lemma bil_elim (d : ℚ) (row : List ℚ) (y : List ℝ) (hrow : row.length = y.length) :
    ∀ (rest : List (List ℚ)) (x : List ℝ),
    (∀ r ∈ rest, r.length = y.length + 1) → rest.length = x.length →
    bil (rest.map (elim d row)) x y = bil (rest.map List.tail) x y
      - lin (rest.map (fun r => r.headD 0)) x / d * lin row y := by
  intro rest
  induction rest with
  | nil => intro x _ _; simp [bil_nil_left, lin_nil_left]
  | cons r rest ih =>
    intro x h1 h2
    cases x with
    | nil => simp at h2
    | cons w x =>
      have hr := h1 r List.mem_cons_self
      cases r with
      | nil => simp at hr
      | cons r0 rs =>
        simp only [List.map_cons, List.headD_cons, List.tail_cons, lin_cons, bil_cons, elim]
        rw [ih x (fun r hr => h1 r (List.mem_cons_of_mem _ hr)) (by simpa using h2),
          lin_elim _ _ _ _ (by simpa using hr) hrow]
        push_cast; ring

lemma lin_zero_row : ∀ (row : List ℚ) (x : List ℝ), (∀ r ∈ row, r = 0) → lin row x = 0 := by
  intro row
  induction row with
  | nil => intro x _; exact lin_nil_left x
  | cons r row ih =>
    intro x h
    cases x with
    | nil => simp [lin]
    | cons z x =>
      rw [lin_cons, ih x (fun r hr => h r (List.mem_cons_of_mem _ hr)), h r List.mem_cons_self]
      simp

/-- Soundness of the semidefiniteness test. -/
theorem psd_sound : ∀ (n : ℕ) (M : List (List ℚ)) (x : List ℝ), psd n M = true →
    x.length = n → M.length = n → 0 ≤ bil M x x := by
  intro n
  induction n with
  | zero =>
    intro M x h hx hM
    have : M = [] := by simpa using hM
    subst this; simp [bil]
  | succ n ih =>
    intro M x h hx hM
    cases M with
    | nil => simp at hM
    | cons r0 rest =>
      cases r0 with
      | nil => simp [psd] at h
      | cons d row =>
        cases x with
        | nil => simp at hx
        | cons z x =>
          have hx' : x.length = n := by simpa using hx
          have hM' : rest.length = n := by simpa using hM
          simp only [psd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
          have h3' : ∀ r ∈ rest, r.length = x.length + 1 := by rw [hx']; exact h3
          have e : bil ((d :: row) :: rest) (z :: x) (z :: x)
              = d * z ^ 2 + 2 * z * lin row x + bil (rest.map List.tail) x x := by
            rw [bil_cons, lin_cons, bil_split z x rest x h3' (by omega), h2]; ring
          rw [e]
          by_cases hd : d = 0
          · simp only [hd, ite_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h4
            have := ih _ x h4.2 hx' (by simpa using hM')
            rw [lin_zero_row row x h4.1, hd]; simpa using this
          · simp only [hd, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h4
            have hpos : (0 : ℝ) < d := by exact_mod_cast h4.1
            have := ih _ x h4.2 hx' (by simpa using hM')
            rw [bil_elim d row x (by omega) rest x h3' (by omega), h2] at this
            have e2 : (d : ℝ) * z ^ 2 + 2 * z * lin row x + bil (rest.map List.tail) x x
                = d * (z + lin row x / d) ^ 2
                  + (bil (rest.map List.tail) x x - lin row x / d * lin row x) := by
              field_simp; ring
            rw [e2]; positivity

end Dodecagonal.Checker
