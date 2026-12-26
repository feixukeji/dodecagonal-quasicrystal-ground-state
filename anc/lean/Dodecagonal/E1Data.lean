import Dodecagonal.QC
/-! # The second-order coefficient `e₁(t)`: counting data -/
namespace Dodecagonal
/-- number of representations as a sum of two elements of `D` -/
def A2 (s : IV) : ℕ := ∑ i, ∑ j, if Dvec i + Dvec j = s then 1 else 0
/-- number of representations as a sum of three elements of `D` -/
def A3 (s : IV) : ℕ := ∑ i, ∑ j, ∑ k, if Dvec i + Dvec j + Dvec k = s then 1 else 0

/-- representatives of the sums of at most three elements of `D`, up to rotation, without `0` and `D` -/
def rp : Fin 50 → IV := ![(-3, -3, 0, 0), (-3, -3, 0, 1), (-3, -3, 0, 2), (-3, -3, 1, 1), (-3, -3, 1, 2), (-3, -3, 2, 2), (-3, -2, 0, 0), (-3, -2, 0, 1), (-3, -2, 0, 2), (-3, -2, 1, 0), (-3, -2, 1, 1), (-3, -2, 1, 2), (-3, -2, 2, 1), (-3, -2, 2, 2), (-3, -1, 0, 0), (-3, -1, 0, 1), (-3, -1, 1, 0), (-3, -1, 1, 1), (-3, -1, 1, 2), (-3, -1, 2, 0), (-3, -1, 2, 1), (-3, -1, 2, 2), (-3, 0, 0, 0), (-3, 0, 1, 0), (-3, 0, 1, 1), (-3, 0, 2, 0), (-3, 0, 2, 1), (-3, 0, 2, 2), (-2, -2, 0, 0), (-2, -2, 0, 1), (-2, -2, 1, 0), (-2, -2, 1, 1), (-2, -2, 2, 1), (-2, -1, 0, 0), (-2, -1, 0, 1), (-2, -1, 1, -1), (-2, -1, 1, 0), (-2, -1, 1, 1), (-2, -1, 2, 0), (-2, 0, 0, 0), (-2, 0, 0, 1), (-2, 0, 1, -1), (-2, 0, 1, 0), (-2, 0, 1, 1), (-2, 0, 2, -1), (-2, 1, 0, 0), (-2, 1, 1, -1), (-2, 1, 1, 0), (-1, -1, 1, 0), (-1, 0, 1, -1)]
def rA : Fin 50 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 2, 2, 0, 2, 6, 0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 6, 2]
def rB : Fin 50 → ℕ := ![1, 3, 3, 3, 6, 3, 3, 6, 3, 3, 15, 15, 6, 15, 3, 3, 6, 15, 6, 3, 15, 15, 1, 3, 3, 3, 6, 3, 24, 48, 15, 48, 15, 48, 48, 6, 48, 72, 15, 24, 15, 15, 48, 48, 3, 3, 6, 15, 72, 48]
def rU : Fin 50 → ℚ := ![1849/33856, 2521/36, 2521/36, 1099/4356, 69961/1587, 1099/4356, 673/19044, 3187/4225, 673/19044, 67/18252, 181/48, 1351/48, 7369/496947, 1351/48, 31/18252, 31/18252, 1129/496947, 139/5808, 7369/496947, 13/19044, 139/5808, 181/48, 13/33856, 7/4356, 13/19044, 7/4356, 1129/496947, 67/18252, 1351/9, 181/12, 43/5808, 181/4, 43/5808, 13/12, 13/12, 19/4225, 1/12, 97/3, 1/48, 7/9, 1/48, 7/48, 1/4, 1/12, 13/36, 13/36, 361/1587, 7/48, 1/3, 1/12]
def rV : Fin 50 → ℚ := ![-2135/67712, -2911/72, -2911/72, -141/968, -13464/529, -141/968, -259/12696, -368/845, -259/12696, -77/36504, -209/96, -65/4, -1416/165649, -65/4, -35/36504, -35/36504, -608/496947, -5/363, -1416/165649, -7/38088, -5/363, -209/96, 7/67712, 5/8712, -7/38088, 5/8712, -608/496947, -77/36504, -260/3, -209/24, -1/242, -209/8, -1/242, -5/8, -5/8, 8/4225, -1/24, -56/3, 1/96, 4/9, 1/96, 1/12, 1/8, -1/24, 5/24, 5/24, 208/1587, 1/12, 0, 1/24]

/-! ### Fast counting -/

/-- code of a vector with small entries -/
def cdZ (v : IV) : ℤ := v.1 + 16 * v.2.1 + 256 * v.2.2.1 + 4096 * v.2.2.2
/-- codes of the elements of `D`, shifted by `4369` -/
def Dcodes : List ℕ := List.ofFn fun i => (cdZ (Dvec i) + 4369).toNat
/-- bit mask of a list of numbers -/
def maskOf (l : List ℕ) : ℕ := l.foldr (fun c m => 1 <<< c ||| m) 0
/-- bit test -/
def tb (m n : ℕ) : ℕ := (m >>> n) % 2

lemma tb_mask (l : List ℕ) (n : ℕ) : tb (maskOf l) n = if n ∈ l then 1 else 0 := by
  have h : (maskOf l).testBit n = decide (n ∈ l) := by
    induction l with
    | nil => simp [maskOf]
    | cons c l ih =>
      rw [maskOf, List.foldr_cons, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      change (decide (c = n) || (maskOf l).testBit n) = _
      rw [ih]
      by_cases h1 : c = n <;> by_cases h2 : n ∈ l <;> simp [h1, h2, eq_comm]
      exact fun h => h1 h.symm
  have h2 : tb (maskOf l) n = ((maskOf l).testBit n).toNat := by
    rw [tb, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (maskOf l / 2 ^ n) with h | h <;> simp [h]
  rw [h2, h]
  by_cases h1 : n ∈ l <;> simp [h1]

/-- boundedness of the entries -/
def Bd (n : ℤ) (v : IV) : Prop := |v.1| ≤ n ∧ |v.2.1| ≤ n ∧ |v.2.2.1| ≤ n ∧ |v.2.2.2| ≤ n
instance (n : ℤ) (v : IV) : Decidable (Bd n v) := by unfold Bd; infer_instance

lemma Bd.add {m n : ℤ} {u v : IV} (hu : Bd m u) (hv : Bd n v) : Bd (m + n) (u + v) := by
  obtain ⟨a, b, c, d⟩ := u
  obtain ⟨a', b', c', d'⟩ := v
  simp only [Bd, Prod.mk_add_mk, abs_le] at *
  omega

lemma Dvec_bd : ∀ i, Bd 1 (Dvec i) := by decide +kernel

lemma cd_inj {u v : IV} (hu : Bd 1 u) (hv : Bd 5 v) (h : cdZ u = cdZ v) : u = v := by
  obtain ⟨a, b, c, d⟩ := u
  obtain ⟨a', b', c', d'⟩ := v
  simp only [Bd, cdZ, abs_le] at *
  obtain ⟨h1, h2, h3, h4⟩ := hu
  obtain ⟨h1', h2', h3', h4'⟩ := hv
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  have e3 : c = c' := by omega
  have e4 : d = d' := by omega
  subst e1 e2 e3 e4; rfl

lemma cd_add (u v : IV) : cdZ (u + v) = cdZ u + cdZ v := by simp only [cdZ, Prod.fst_add, Prod.snd_add]; ring

lemma cd_lb {n : ℤ} {v : IV} (h : Bd n v) : -(4369 * n) ≤ cdZ v := by
  simp only [Bd, abs_le, cdZ] at *; omega

lemma count_D {v : IV} (hv : Bd 5 v) {n : ℕ} (hn : (n : ℤ) = cdZ v + 21845) :
    (∑ k, if Dvec k = v then 1 else 0) = if n ∈ Dcodes.map (· + 17476) then 1 else 0 := by
  have h1 : (n ∈ Dcodes.map (· + 17476)) ↔ ∃ k, Dvec k = v := by
    simp only [Dcodes, List.mem_map, List.mem_ofFn, exists_exists_eq_and]
    refine exists_congr fun k => ?_
    have h2 := cd_lb (Dvec_bd k)
    constructor
    · intro h
      refine cd_inj (Dvec_bd k) hv ?_
      omega
    · intro h; rw [h] at h2 ⊢; omega
  by_cases h : ∃ k, Dvec k = v
  · rw [if_pos (h1.2 h)]
    obtain ⟨k, hk⟩ := h
    rw [Finset.sum_eq_single k]
    · rw [if_pos hk]
    · intro j _ hj; rw [if_neg]; intro h'; exact hj (Dvec_injective (h'.trans hk.symm))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg (fun h' => h (h1.1 h'))]
    exact Finset.sum_eq_zero fun k _ => if_neg fun h' => h ⟨k, h'⟩

/-- the mask, shifted -/
def Dmask : ℕ := maskOf (Dcodes.map (· + 17476))

lemma sum_ofFn (g : ℕ → ℕ) : (Dcodes.map g).sum = ∑ i, g (cdZ (Dvec i) + 4369).toNat := by
  rw [Dcodes, List.map_ofFn, List.sum_ofFn]; rfl

/-- fast version of `A2`, `c = cdZ s + 17476` -/
def A2f (c : ℕ) : ℕ := (Dcodes.map fun x => tb Dmask (c + x)).sum
/-- fast version of `A3`, `c = cdZ s + 13107` -/
def A3f (c : ℕ) : ℕ := (Dcodes.map fun x => (Dcodes.map fun y => tb Dmask (c + x + y)).sum).sum

lemma negI_bij : Function.Bijective negI := Function.Involutive.bijective negI_negI

lemma A2_eq {s : IV} (hs : Bd 3 s) : A2 s = A2f (cdZ s + 17476).toNat := by
  rw [A2f, sum_ofFn, A2, ← negI_bij.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : Bd 5 (s + Dvec i) := by
    have := hs.add (Dvec_bd i); simp only [Bd] at *; omega
  have h1 := cd_lb hs
  have h2 := cd_lb (Dvec_bd i)
  rw [Dmask, tb_mask, ← count_D hb (n := (cdZ s + 17476).toNat + (cdZ (Dvec i) + 4369).toNat) (by rw [cd_add]; omega)]
  · refine Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
    rw [Dvec_negI, neg_add_eq_iff_eq_add, add_comm s]

lemma A3_eq {s : IV} (hs : Bd 3 s) : A3 s = A3f (cdZ s + 13107).toNat := by
  rw [A3f, sum_ofFn, A3, ← negI_bij.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_ofFn, ← negI_bij.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : Bd 5 (s + Dvec i + Dvec j) := (hs.add (Dvec_bd i)).add (Dvec_bd j)
  have h1 := cd_lb hs
  have h2 := cd_lb (Dvec_bd i)
  have h3 := cd_lb (Dvec_bd j)
  rw [Dmask, tb_mask, ← count_D hb (n := (cdZ s + 13107).toNat + (cdZ (Dvec i) + 4369).toNat + (cdZ (Dvec j) + 4369).toNat)
    (by rw [cd_add, cd_add]; omega)]
  · refine Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
    rw [Dvec_negI, Dvec_negI, ← neg_add, neg_add_eq_iff_eq_add]
    constructor <;> intro h <;> rw [h] <;> abel

lemma rp_bd : ∀ i, Bd 3 (rp i) := by decide +kernel
lemma A2_code : ∀ i, A2f (cdZ (rp i) + 17476).toNat = rA i := by decide +kernel
lemma A3_code : ∀ i, A3f (cdZ (rp i) + 13107).toNat = rB i := by decide +kernel
lemma rA_eq (i : Fin 50) : A2 (rp i) = rA i := by rw [A2_eq (rp_bd i), A2_code]
lemma rB_eq (i : Fin 50) : A3 (rp i) = rB i := by rw [A3_eq (rp_bd i), A3_code]
lemma A2_zero : A2 0 = 24 := by rw [A2_eq (by decide)]; decide +kernel
lemma A3_zero : A3 0 = 192 := by rw [A3_eq (by decide)]; decide +kernel
end Dodecagonal
