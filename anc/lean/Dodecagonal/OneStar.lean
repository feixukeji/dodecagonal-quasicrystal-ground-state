import Dodecagonal.OneStarCert4
import Dodecagonal.OneStarCert5
import Dodecagonal.Rigid

/-!
# Theorem 5.1: fields on one star
-/

open Complex Finset

namespace Dodecagonal.OneStar

open Checker

/-- `P_t` of (5.1), as a real number. -/
noncomputable def Pt (t : ℝ) (a : Fin 24 → ℂ) : ℝ :=
  ((12 - 282 * t : ℝ) * m2 a - m3 a + (t : ℝ) * m4 a + (3384 * t - 96 : ℝ)).re

/-- Extension of the amplitudes to `ℕ`, with value `1` at `24`. -/
noncomputable def ext (a : Fin 24 → ℂ) (i : ℕ) : ℂ := if h : i < 24 then a ⟨i, h⟩ else 1

lemma ext_fin (a : Fin 24 → ℂ) (i : Fin 24) : ext a i.1 = a i := by simp [ext]

lemma negN_fin : ∀ i : Fin 24, negN i.1 = (negI i).1 := by decide +kernel
lemma negN_lt : ∀ i < 25, negN i < 25 := by decide +kernel

lemma conj_ext {a : Fin 24 → ℂ} (ha : ∀ i, a (negI i) = (starRingEnd ℂ) (a i)) {i : ℕ}
    (hi : i < 25) : (starRingEnd ℂ) (ext a i) = ext a (negN i) := by
  by_cases h : i < 24
  · have := negN_fin ⟨i, h⟩
    simp only at this
    rw [this, ext_fin, ha, ← ext_fin a ⟨i, h⟩]
  · have : i = 24 := by omega
    subst this
    simp [ext, negN]

/-- Value of a monomial given by a pair of indices. -/
noncomputable def mon (a : Fin 24 → ℂ) (m : ℕ × ℕ) : ℂ := ext a m.1 * ext a m.2

/-- `row · v` for integer rows. -/
noncomputable def linC (a : Fin 24 → ℂ) : List (ℕ × ℕ) → List ℤ → ℂ
  | m :: ms, c :: cs => c * mon a m + linC a ms cs
  | _, _ => 0

section
variable {a : Fin 24 → ℂ} (ha : ∀ i, a (negI i) = (starRingEnd ℂ) (a i))
include ha

lemma conj_mon {m : ℕ × ℕ} (h : m.1 < 25 ∧ m.2 < 25) :
    ext a (negN m.1) * ext a (negN m.2) = (starRingEnd ℂ) (mon a m) := by
  rw [mon, map_mul, conj_ext ha h.1, conj_ext ha h.2]

lemma dec_key_mon {m m' : ℕ × ℕ} (h : m.1 < 25 ∧ m.2 < 25) (h' : m'.1 < 25 ∧ m'.2 < 25) :
    dec (ext a) (key (negN m.1) (negN m.2) m'.1 m'.2) = (starRingEnd ℂ) (mon a m) * mon a m' := by
  rw [dec_key _ (negN_lt _ h.1) (negN_lt _ h.2) h'.1 h'.2, conj_mon ha h]; rfl

lemma val_rowTerms {p : ℕ × ℕ} (hp : p.1 < 25 ∧ p.2 < 25) :
    ∀ (ms : List (ℕ × ℕ)) (cs : List ℤ), (∀ m ∈ ms, m.1 < 25 ∧ m.2 < 25) →
    val (dec (ext a)) (rowTerms p ms cs) = (starRingEnd ℂ) (mon a p) * linC a ms cs := by
  intro ms
  induction ms with
  | nil => intro cs _; simp [rowTerms, linC, Checker.val]
  | cons m ms ih =>
    intro cs h
    cases cs with
    | nil => simp [rowTerms, linC, Checker.val]
    | cons c cs =>
      rw [rowTerms, val_cons, ih cs (fun m hm => h m (List.mem_cons_of_mem _ hm)),
        dec_key_mon ha hp (h m List.mem_cons_self), linC]
      ring

omit ha in
lemma re_linC (z : ℂ) : ∀ (ms : List (ℕ × ℕ)) (cs : List ℤ),
    ((starRingEnd ℂ) z * linC a ms cs).re
      = z.re * lin (cs.map fun x : ℤ => (x : ℚ)) (ms.map fun m => (mon a m).re)
        + z.im * lin (cs.map fun x : ℤ => (x : ℚ)) (ms.map fun m => (mon a m).im) := by
  intro ms
  induction ms with
  | nil => intro cs; simp [linC, lin]
  | cons m ms ih =>
    intro cs
    cases cs with
    | nil => simp [linC, lin]
    | cons c cs =>
      rw [linC, mul_add, Complex.add_re, ih cs]
      simp only [List.map_cons, lin_cons]
      simp [Complex.mul_re, Complex.mul_im]
      ring

lemma re_gramTerms (all : List (ℕ × ℕ)) (hall : ∀ m ∈ all, m.1 < 25 ∧ m.2 < 25) :
    ∀ (ps : List (ℕ × ℕ)) (rs : List (List ℤ)), (∀ m ∈ ps, m.1 < 25 ∧ m.2 < 25) →
    (val (dec (ext a)) (gramTerms all ps rs)).re
      = bil (rs.map fun r => r.map fun x : ℤ => (x : ℚ)) (ps.map fun m => (mon a m).re)
          (all.map fun m => (mon a m).re)
        + bil (rs.map fun r => r.map fun x : ℤ => (x : ℚ)) (ps.map fun m => (mon a m).im)
          (all.map fun m => (mon a m).im) := by
  intro ps
  induction ps with
  | nil => intro rs _; simp [gramTerms, bil, Checker.val]
  | cons p ps ih =>
    intro rs h
    cases rs with
    | nil => simp [gramTerms, bil, Checker.val]
    | cons r rs =>
      rw [gramTerms, val_append, Complex.add_re, ih rs (fun m hm => h m (List.mem_cons_of_mem _ hm)),
        val_rowTerms ha (h p List.mem_cons_self) all r hall, re_linC]
      simp only [List.map_cons, bil_cons]
      ring

lemma gram_nonneg {b : List (ℕ × ℕ) × List (List ℤ)}
    (h : (b.1.all (fun m => decide (m.1 < 25) && decide (m.2 < 25)) &&
      decide (b.2.length = b.1.length) &&
      psd b.1.length (b.2.map fun r => r.map fun x : ℤ => (x : ℚ))) = true) :
    0 ≤ (val (dec (ext a)) (gramTerms b.1 b.1 b.2)).re := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [re_gramTerms ha _ h1 _ _ h1]
  exact add_nonneg (psd_sound _ _ _ h3 (by simp) (by simpa using h2))
    (psd_sound _ _ _ h3 (by simp) (by simpa using h2))

lemma val_diffTerms (E : ℤ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (h : d.1.1 < 25 ∧ d.1.2 < 25)
    (h' : d.2.1 < 25 ∧ d.2.2 < 25) :
    val (dec (ext a)) (diffTerms E d) = ((E * ‖mon a d.1 - mon a d.2‖ ^ 2 : ℝ) : ℂ) := by
  rw [diffTerms, val_cons, val_cons, val_cons, val_cons, val_nil]
  simp only
  rw [dec_key_mon ha h h, dec_key_mon ha h' h', dec_key_mon ha h h', dec_key_mon ha h' h]
  have := conj_mul_self_of_norm (k := mon a d.1 - mon a d.2)
  push_cast
  push_cast at this
  rw [← this, map_sub]
  ring

end

/-! ### The target polynomial -/

lemma codeList_eq : codeList = (List.finRange 24).map fun i => (codeV (Dvec i), i.1) := by
  decide +kernel

lemma code_pos : ∀ i, 0 < codeV (Dvec i) := by decide +kernel

lemma Dvec_bound : ∀ i, (-2 ≤ (Dvec i).1 ∧ (Dvec i).1 ≤ 2) ∧ (-2 ≤ (Dvec i).2.1 ∧ (Dvec i).2.1 ≤ 2) ∧
    (-2 ≤ (Dvec i).2.2.1 ∧ (Dvec i).2.2.1 ≤ 2) ∧ (-2 ≤ (Dvec i).2.2.2 ∧ (Dvec i).2.2.2 ≤ 2) := by
  decide +kernel

lemma code_three (i j k : Fin 24) :
    (codeV (Dvec k) = 405900 - (codeV (Dvec i) + codeV (Dvec j))) ↔
      Dvec i + Dvec j + Dvec k = 0 := by
  have h1 := Dvec_bound i; have h2 := Dvec_bound j; have h3 := Dvec_bound k
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, codeV]
  omega

lemma code_four (i j k l : Fin 24) :
    (codeV (Dvec l) = 541200 - (codeV (Dvec i) + codeV (Dvec j) + codeV (Dvec k))) ↔
      Dvec i + Dvec j + Dvec k + Dvec l = 0 := by
  have h1 := Dvec_bound i; have h2 := Dvec_bound j; have h3 := Dvec_bound k
  have h4 := Dvec_bound l
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, codeV]
  omega

lemma sum_findIdx (h : ℕ → ℂ) (t : ℕ) : ∀ L : List (ℕ × ℕ), (L.map Prod.fst).Nodup →
    ((findIdx t L).map h).sum = (L.map fun p => if p.1 = t then h p.2 else 0).sum := by
  intro L
  induction L with
  | nil => intro _; simp [findIdx]
  | cons p L ih =>
    intro hn
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hp : p.1 = t
    · have : (L.map fun p => if p.1 = t then h p.2 else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        rw [if_neg]
        intro hrt
        exact hn.1 (List.mem_map.2 ⟨r, hr, hrt.trans hp.symm⟩)
      simp [findIdx, hp, this]
    · simp [findIdx, hp, ih hn.2]

lemma codeList_nodup : (codeList.map Prod.fst).Nodup := by decide +kernel

lemma sum_codeList (F : ℕ × ℕ → ℂ) :
    (codeList.map F).sum = ∑ i : Fin 24, F (codeV (Dvec i), i.1) := by
  rw [codeList_eq, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; rfl

lemma sum_findIdx' (h : ℕ → ℂ) (t : ℕ) :
    ((findIdx t codeList).map h).sum = ∑ l : Fin 24, if codeV (Dvec l) = t then h l.1 else 0 := by
  rw [sum_findIdx h t _ codeList_nodup, sum_codeList]

lemma val_flatMap {α : Type*} (f : ℕ → ℂ) (g : α → List (ℕ × ℤ)) : ∀ l : List α,
    val f (l.flatMap g) = (l.map fun x => val f (g x)).sum := by
  intro l
  induction l with
  | nil => simp [Checker.val]
  | cons x l ih => simp [List.flatMap_cons, val_append, ih]

lemma val_map {α : Type*} (f : ℕ → ℂ) (g : α → ℕ × ℤ) (l : List α) :
    val f (l.map g) = (l.map fun x => ((g x).2 : ℂ) * f (g x).1).sum := by
  simp [Checker.val, List.map_map, Function.comp_def]

lemma ext_24 (a : Fin 24 → ℂ) : ext a 24 = 1 := by simp [ext]

lemma range24 : List.range 24 = (List.finRange 24).map Fin.val := by decide +kernel

lemma sum_range24 (F : ℕ → ℂ) : ((List.range 24).map F).sum = ∑ i : Fin 24, F i.1 := by
  rw [range24, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; rfl

lemma val_m2Terms (a : Fin 24 → ℂ) (c : ℤ) : val (dec (ext a)) (m2Terms c) = c * m2 a := by
  rw [m2Terms, val_map, sum_range24, m2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dec_key _ (negN_lt _ (by omega)) (by omega) (by norm_num) (by norm_num), ext_24, negN_fin,
    ext_fin, ext_fin]; ring

lemma val_m3Terms (a : Fin 24 → ℂ) (c : ℤ) : val (dec (ext a)) (m3Terms c) = c * m3 a := by
  rw [m3Terms, val_flatMap, sum_codeList, m3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_flatMap, sum_codeList, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [val_map, sum_findIdx', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [code_three]
  split_ifs
  · rw [dec_key _ (by omega) (by omega) (by omega) (by norm_num), ext_24, ext_fin, ext_fin, ext_fin]
    ring
  · simp

lemma val_m4Terms (a : Fin 24 → ℂ) (c : ℤ) : val (dec (ext a)) (m4Terms c) = c * m4 a := by
  rw [m4Terms, val_flatMap, sum_codeList, m4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_flatMap, sum_codeList, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [val_flatMap, sum_codeList, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [val_map, sum_findIdx', Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [code_four]
  split_ifs
  · rw [dec_key _ (by omega) (by omega) (by omega) (by omega), ext_fin, ext_fin, ext_fin, ext_fin]
    ring
  · simp

/-! ### The certified lower bound -/

/-- Sum of the squared differences of the listed monomials. -/
noncomputable def diffSum (a : Fin 24 → ℂ) (df : List ((ℕ × ℕ) × (ℕ × ℕ))) : ℝ :=
  (df.map fun d => ‖mon a d.1 - mon a d.2‖ ^ 2).sum

lemma re_list_sum (l : List ℂ) : l.sum.re = (l.map Complex.re).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem cert_bound {a : Fin 24 → ℂ} (ha : ∀ i, a (negI i) = (starRingEnd ℂ) (a i))
    {N' E τ : ℤ} {bl : List (List (ℕ × ℕ) × List (List ℤ))} {df : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hN : 0 < N') (h1 : blocksOK bl = true)
    (h2 : zeroSum 19 (allTerms (141 * N') E τ bl df) = true)
    (h3 : ∀ d ∈ df, (d.1.1 < 25 ∧ d.1.2 < 25) ∧ (d.2.1 < 25 ∧ d.2.2 < 25)) :
    (E : ℝ) * diffSum a df ≤ (141 * N') * Pt (τ / 141) a := by
  have h := val_eq_zero 19 (dec (ext a)) _ h2
  have h141 : (141 * N') / 141 = N' := by omega
  rw [allTerms, val_append, val_append, val_append, val_append, val_append, val_m2Terms,
    val_m3Terms, val_m4Terms, val_cons, val_nil, val_flatMap, val_flatMap, h141,
    dec_key _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), ext_24] at h
  have hr := congrArg Complex.re h
  rw [Complex.add_re, Complex.add_re, Complex.zero_re, re_list_sum, re_list_sum] at hr
  have hb : 0 ≤ ((bl.map fun b => val (dec (ext a)) (gramTerms b.1 b.1 b.2)).map Complex.re).sum := by
    apply List.sum_nonneg
    intro x hx
    simp only [List.map_map, List.mem_map, Function.comp] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    rw [blocksOK, List.all_eq_true] at h1
    exact gram_nonneg ha (h1 b hb)
  have hd : ((df.map fun d => val (dec (ext a)) (diffTerms E d)).map Complex.re).sum
      = E * diffSum a df := by
    rw [diffSum, ← List.sum_map_mul_left, List.map_map]
    congr 1
    apply List.map_congr_left
    intro d hd
    simp only [Function.comp]
    rw [val_diffTerms ha E d (h3 d hd).1 (h3 d hd).2, Complex.ofReal_re]
  rw [hd] at hr
  have hP : ((((-(141 * N' * 12 - 282 * τ * N') : ℤ) : ℂ) * m2 a + ((141 * N' : ℤ) : ℂ) * m3 a +
      ((-(τ * N') : ℤ) : ℂ) * m4 a + (((-(3384 * τ * N' - 96 * (141 * N')) : ℤ) : ℂ) * (1 * 1 * (1 * 1)) + 0)).re)
      = -((141 * N') * Pt (τ / 141) a) := by
    have : ((((-(141 * N' * 12 - 282 * τ * N') : ℤ) : ℂ) * m2 a + ((141 * N' : ℤ) : ℂ) * m3 a +
      ((-(τ * N') : ℤ) : ℂ) * m4 a + (((-(3384 * τ * N' - 96 * (141 * N')) : ℤ) : ℂ) * (1 * 1 * (1 * 1)) + 0)))
      = ((-(141 * N') : ℝ) : ℂ) * ((12 - 282 * ((τ : ℝ) / 141) : ℝ) * m2 a - m3 a
          + (((τ : ℝ) / 141 : ℝ) : ℂ) * m4 a + (3384 * ((τ : ℝ) / 141) - 96 : ℝ)) := by
      push_cast; ring
    rw [this, Complex.re_ofReal_mul, Pt]; ring
  rw [hP] at hr
  linarith

lemma N4_eq : N4 = 141 * (N4 / 141) := by decide +kernel
lemma N5_eq : N5 = 141 * (N5 / 141) := by decide +kernel

lemma diffs4_lt : ∀ d ∈ diffs4, (d.1.1 < 25 ∧ d.1.2 < 25) ∧ (d.2.1 < 25 ∧ d.2.2 < 25) := by
  decide +kernel
lemma diffs5_lt : ∀ d ∈ diffs5, (d.1.1 < 25 ∧ d.1.2 < 25) ∧ (d.2.1 < 25 ∧ d.2.2 < 25) := by
  decide +kernel

/-- Quantitative form of Theorem 5.1 at `t = 4/141`. -/
theorem Pt4_bound {a : Fin 24 → ℂ} (ha : ∀ i, a (negI i) = (starRingEnd ℂ) (a i)) :
    1 / 100 * diffSum a diffs4 ≤ Pt (4 / 141) a := by
  have h := cert_bound ha (N' := N4 / 141) (E := E4) (τ := 4) (by decide +kernel) blocksOK4
    (by rw [← N4_eq]; exact identity4) diffs4_lt
  have e : (E4 : ℝ) = 1 / 100 * (141 * ((N4 / 141 : ℤ) : ℝ)) := by
    have : E4 * 100 = 141 * (N4 / 141) := by decide +kernel
    have h' : (E4 : ℝ) * 100 = 141 * ((N4 / 141 : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  have hp : (0 : ℝ) < 141 * ((N4 / 141 : ℤ) : ℝ) := by
    have : (0 : ℤ) < 141 * (N4 / 141) := by decide +kernel
    exact_mod_cast this
  rw [e] at h
  push_cast at h
  nlinarith

/-- Quantitative form of Theorem 5.1 at `t = 5/141`. -/
theorem Pt5_bound {a : Fin 24 → ℂ} (ha : ∀ i, a (negI i) = (starRingEnd ℂ) (a i)) :
    1 / 100 * diffSum a diffs5 ≤ Pt (5 / 141) a := by
  have h := cert_bound ha (N' := N5 / 141) (E := E5) (τ := 5) (by decide +kernel) blocksOK5
    (by rw [← N5_eq]; exact identity5) diffs5_lt
  have e : (E5 : ℝ) = 1 / 100 * (141 * ((N5 / 141 : ℤ) : ℝ)) := by
    have : E5 * 100 = 141 * (N5 / 141) := by decide +kernel
    have h' : (E5 : ℝ) * 100 = 141 * ((N5 / 141 : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  have hp : (0 : ℝ) < 141 * ((N5 / 141 : ℤ) : ℝ) := by
    have : (0 : ℤ) < 141 * (N5 / 141) := by decide +kernel
    exact_mod_cast this
  rw [e] at h
  push_cast at h
  nlinarith

end Dodecagonal.OneStar
