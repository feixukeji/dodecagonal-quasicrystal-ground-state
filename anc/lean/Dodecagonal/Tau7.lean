import Dodecagonal.Tau6
import Dodecagonal.BetweenPoint2

/-! # The certificate principle for ergodic fields -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace
open Rep
attribute [local irreducible] starSet M4 M2 at4

/-- An abstract certificate: a kernel on pairs of pairs with the properties (C1), (C2), (C3) of Proposition 4.2. -/
structure ACert (κ : ℝ) (w : ℂ → ℂ → ℂ → ℂ → ℝ) : Prop where
  meas : Measurable fun x : W4 => w (x 0) (x 1) (x 2) (x 3)
  bdd : ∃ C : ℝ, ∀ x : W4, |w (x 0) (x 1) (x 2) (x 3)| ≤ C
  swap34 : ∀ k l m n, w k l n m = w k l m n
  swap12 : ∀ k l m n, w l k m n = w k l m n
  opp : ∀ k l m n, k + l = 0 → w k l m n = 0
  tied : ∀ k l m n, k ∈ Kset → l ∈ Kset → starIdx k = starIdx l → w k l m n = 0
  c1 : ∀ s : ℂ, s ≠ 0 → ∀ p : SJ → ℂ × ℂ, (∀ i, (p i).1 + (p i).2 = s) → (Matrix.of fun i j => w (p i).1 (p i).2 (-(p j).1) (-(p j).2)).PosSemidef
  c2 : ∀ k l, Mix (k, l) → w k l (-k) (-l) + w k (-l) (-k) l ≤ 3 - κ
  c3 : ∀ k l m n, Between.Good k l m n → w k l m n + w k m l n + w k n l m = 3

/-- the weight of a quadruple for its first splitting -/
noncomputable def w1 (w : ℂ → ℂ → ℂ → ℂ → ℝ) (x : W4) : ℂ := (w (x 0) (x 1) (x 2) (x 3) : ℂ)
noncomputable def wS (w : ℂ → ℂ → ℂ → ℂ → ℝ) (k l m n : ℂ) : ℝ := w k l m n + w k m l n + w k n l m

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
  {f : Lp ℂ 4 P} [ErgodicVAdd ℂ Ω P] {κ : ℝ} {w : ℂ → ℂ → ℂ → ℂ → ℝ}

lemma ACert.bm (h : ACert κ w) : BmW (w1 w) := by
  obtain ⟨C, hC⟩ := h.bdd
  exact ⟨measurable_ofReal.comp h.meas, C, fun x => by rw [w1, norm_real]; exact hC x⟩

lemma neg_ne_zero_sum {p : ℂ × ℂ} {s : ℂ} (h : p.1 + p.2 = s) : (-p.1) + (-p.2) = -s := by rw [← h]; ring

/-- First step: `∫ w dτ ≥ 0`. -/
lemma ACert.nonneg (h : ACert κ w) (S : SheetDec f (Gs f)) : 0 ≤ (Quad S (w1 w)).re := by
  have hq := h.bm
  have hz : ∀ p : ℂ × ℂ, w1 w (qZ p) = 0 := fun p => by
    have h1 := h.opp p.1 (-p.1) p.2 (-p.2) (by ring)
    simp only [w1, qZ, Matrix.cons_val, h1]; simp
  rw [Quad]
  simp only [hz, integral_zero, zero_add]
  set A : SJ → SJ → ℂ → ℝ := fun i j s => w (-(pJ i s).1) (-(pJ i s).2) (pJ j s).1 (pJ j s).2 with hA
  have hAb : ∀ i j, Bmu fun s => (A i j s : ℂ) := by
    intro i j
    obtain ⟨h1, C, hC⟩ := hq
    exact ⟨h1.comp (qJ_meas i j), C, fun s => hC (qJ i j s)⟩
  have e : ∀ i j, ∫ s, w1 w (qJ i j s) * S.D i j s ∂((R2 P).spec (S.v j)) = ⟪S.v i, (R2 P).sp (S.v j) fun s => (A i j s : ℂ)⟫_ℂ := by
    intro i j
    rw [S.corr i j _ (hAb i j)]; rfl
  simp only [e]
  refine matpos_gen (R2 P) S.v A hAb fun s => ?_
  by_cases hs : s = 0
  · have : (Matrix.of fun i j => A i j s) = 0 := by
      ext i j
      exact h.opp _ _ _ _ (by rw [neg_ne_zero_sum (pJ_sum i s), hs, neg_zero])
    rw [this]; exact Matrix.PosSemidef.zero
  · have := h.c1 (-s) (neg_ne_zero.2 hs) (fun i => (-(pJ i s).1, -(pJ i s).2)) fun i => neg_ne_zero_sum (pJ_sum i s)
    simpa only [neg_neg] using this

/-- the permutations used in the symmetrization -/
def p132 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
def p1423 : Equiv.Perm (Fin 4) := ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩

/-- Second step: symmetrization. -/
lemma ACert.symm (h : ACert κ w) (hr : star f = f) (S : SheetDec f (Gs f)) : Quad S (w1 (wS w)) = 3 * Quad S (w1 w) := by
  have hq := h.bm
  have h1 := Quad_perm hr S p132 hq
  have h2 := Quad_perm hr S p1423 hq
  have b1 := hq.comp (perm_meas p132)
  have b2 := hq.comp (perm_meas p1423)
  have e : w1 (wS w) = fun x => (w1 w x + w1 w fun i => x (p132 i)) + w1 w fun i => x (p1423 i) := by
    funext x
    have e2 : w1 w (fun i => x (p132 i)) = (w (x 0) (x 2) (x 1) (x 3) : ℂ) := rfl
    have e3 : w1 w (fun i => x (p1423 i)) = (w (x 0) (x 3) (x 1) (x 2) : ℂ) := rfl
    rw [e2, e3]; simp only [w1, wS]; push_cast; ring
  rw [e, Quad_add S (hq.add b1) b2, Quad_add S hq b1, h1, h2]; ring

/-- the quadruples `(k, -k, l, -l)` with `k`, `l` in different stars -/
def O2 : Set W4 := {x | x 1 = -x 0 ∧ x 3 = -x 2 ∧ Mix (x 0, x 2)}
lemma O2_ms : MeasurableSet O2 := by
  have h1 : MeasurableSet {x : W4 | x 1 = -x 0} := measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _).neg
  have h2 : MeasurableSet {x : W4 | x 3 = -x 2} := measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _).neg
  have h3 : MeasurableSet {x : W4 | Mix (x 0, x 2)} := 
    ((measurable_pi_apply (0 : Fin 4)).prodMk (measurable_pi_apply (2 : Fin 4)) : Measurable fun x : W4 => (x 0, x 2)) Mix_ms
  exact h1.inter (h2.inter h3)

lemma Mix.neg_ne {k l : ℂ} (h : Mix (k, l)) : k + l ≠ 0 ∧ k + -l ≠ 0 := by
  refine ⟨fun h' => h.2.2 ?_, fun h' => h.2.2 ?_⟩
  · rw [show l = -k by linear_combination h', starIdx_neg]
  · rw [show l = k by linear_combination -h']

open Classical in
lemma ind_ite {A : Set W4} {u : W4 → ℂ} {y : W4} {p : Prop} (h : y ∈ A ↔ p) : A.indicator u y = if p then u y else 0 := by
  by_cases h' : p
  · rw [if_pos h', Set.indicator_of_mem (h.2 h')]
  · rw [if_neg h', Set.indicator_of_notMem (fun h'' => h' (h.1 h''))]

/-- the pointwise identity behind the third step -/
lemma ACert.point (h : ACert κ w) (x : W4) (hx : Sup f x) :
    1 - (Del4.indicator (fun _ => 1) x : ℂ) = (1 / 3) * w1 (wS w) x + ((O2.indicator (fun y => 1 - (1 / 3) * w1 (wS w) y) x
      + O2.indicator (fun y => 1 - (1 / 3) * w1 (wS w) y) fun i => x (p132 i)) + O2.indicator (fun y => 1 - (1 / 3) * w1 (wS w) y) fun i => x (p1423 i)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = x 0 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ k, k = x 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ k, k = x 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ k, k = x 3 := ⟨_, rfl⟩
  have K0 : k ∈ Kset := hk ▸ hx.K 0
  have K1 : l ∈ Kset := hl ▸ hx.K 1
  have K2 : m ∈ Kset := hm ▸ hx.K 2
  have K3 : n ∈ Kset := hn ▸ hx.K 3
  have hs : k + l + m + n = 0 := by rw [hk, hl, hm, hn]; exact hx.sum
  have e0 : w1 (wS w) x = (wS w k l m n : ℂ) := by rw [hk, hl, hm, hn]; rfl
  have e1 : w1 (wS w) (fun i => x (p132 i)) = (wS w k l m n : ℂ) := by
    have : w1 (wS w) (fun i => x (p132 i)) = (wS w k m l n : ℂ) := by rw [hk, hl, hm, hn]; rfl
    rw [this, wS, wS, h.swap34 k n l m]; push_cast; ring
  have e2 : w1 (wS w) (fun i => x (p1423 i)) = (wS w k l m n : ℂ) := by
    have : w1 (wS w) (fun i => x (p1423 i)) = (wS w k n l m : ℂ) := by rw [hk, hl, hm, hn]; rfl
    rw [this, wS, wS, h.swap34 k l m n, h.swap34 k m l n]; push_cast; ring
  have o0 : x ∈ O2 ↔ l = -k ∧ n = -m ∧ Mix (k, m) := by rw [hk, hl, hm, hn]; rfl
  have o1 : (fun i => x (p132 i)) ∈ O2 ↔ m = -k ∧ n = -l ∧ Mix (k, l) := by rw [hk, hl, hm, hn]; rfl
  have o2 : (fun i => x (p1423 i)) ∈ O2 ↔ n = -k ∧ m = -l ∧ Mix (k, l) := by rw [hk, hl, hm, hn]; rfl
  have d0 : x ∈ Del4 ↔ starIdx l = starIdx k ∧ starIdx m = starIdx k ∧ starIdx n = starIdx k := by
    rw [hk, hl, hm, hn]
    refine ⟨fun h => ⟨h.2 1, h.2 2, h.2 3⟩, fun h => ⟨hx.K, fun i => ?_⟩⟩
    fin_cases i
    · rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  rw [ind_ite d0, ind_ite o0, ind_ite o1, ind_ite o2]
  simp only [e0, e1, e2]
  by_cases hD : starIdx l = starIdx k ∧ starIdx m = starIdx k ∧ starIdx n = starIdx k
  · have hW : wS w k l m n = 0 := by
      rw [wS, h.tied _ _ _ _ K0 K1 hD.1.symm, h.tied _ _ _ _ K0 K2 hD.2.1.symm, h.tied _ _ _ _ K0 K3 hD.2.2.symm]; ring
    have n0 : ¬ Mix (k, m) := fun h => h.2.2 hD.2.1.symm
    have n1 : ¬ Mix (k, l) := fun h => h.2.2 hD.1.symm
    rw [if_pos hD, hW]; simp [n0, n1]
  rw [if_neg hD]
  by_cases h2 : k + l = 0
  · have hl' : l = -k := by linear_combination h2
    have hn' : n = -m := by linear_combination hs - h2
    have hM : Mix (k, m) := ⟨K0, K2, fun h' => hD ⟨by rw [hl', starIdx_neg], h'.symm, by rw [hn', starIdx_neg]; exact h'.symm⟩⟩
    have n1 : ¬ (m = -k ∧ n = -l ∧ Mix (k, l)) := fun h' => hM.neg_ne.1 (by rw [h'.1]; ring)
    have n2 : ¬ (n = -k ∧ m = -l ∧ Mix (k, l)) := fun h' => h'.2.2.neg_ne.1 h2
    rw [if_pos ⟨hl', hn', hM⟩, if_neg n1, if_neg n2]; ring
  have n0 : ¬ (l = -k ∧ n = -m ∧ Mix (k, m)) := fun h' => h2 (by rw [h'.1]; ring)
  rw [if_neg n0]
  by_cases h3 : k + m = 0
  · have hm' : m = -k := by linear_combination h3
    have hn' : n = -l := by linear_combination hs - h3
    have hM : Mix (k, l) := ⟨K0, K1, fun h' => hD ⟨h'.symm, by rw [hm', starIdx_neg], by rw [hn', starIdx_neg]; exact h'.symm⟩⟩
    have n2 : ¬ (n = -k ∧ m = -l ∧ Mix (k, l)) := fun h' => hM.neg_ne.2 (by linear_combination hm' - h'.2.1)
    rw [if_pos ⟨hm', hn', hM⟩, if_neg n2]; ring
  have n1 : ¬ (m = -k ∧ n = -l ∧ Mix (k, l)) := fun h' => h3 (by rw [h'.1]; ring)
  rw [if_neg n1]
  by_cases h4 : k + n = 0
  · have hn' : n = -k := by linear_combination h4
    have hm' : m = -l := by linear_combination hs - h4
    have hM : Mix (k, l) := ⟨K0, K1, fun h' => hD ⟨h'.symm, by rw [hm', starIdx_neg]; exact h'.symm, by rw [hn', starIdx_neg]⟩⟩
    rw [if_pos ⟨hn', hm', hM⟩]; ring
  have n2 : ¬ (n = -k ∧ m = -l ∧ Mix (k, l)) := fun h' => h4 (by rw [h'.1]; ring)
  rw [if_neg n2, wS, h.c3 k l m n ⟨K0, K1, K2, K3, hs, h2, h3, h4, hD⟩]; push_cast; ring

lemma ACert.symm_bm (h : ACert κ w) : BmW (w1 (wS w)) := by
  have hq := h.bm
  have e : w1 (wS w) = fun x => (w1 w x + w1 w fun i => x (p132 i)) + w1 w fun i => x (p1423 i) := by
    funext x
    have e2 : w1 w (fun i => x (p132 i)) = (w (x 0) (x 2) (x 1) (x 3) : ℂ) := rfl
    have e3 : w1 w (fun i => x (p1423 i)) = (w (x 0) (x 3) (x 1) (x 2) : ℂ) := rfl
    rw [e2, e3]; simp only [w1, wS]; push_cast; ring
  rw [e]
  exact (hq.add (hq.comp (perm_meas p132))).add (hq.comp (perm_meas p1423))
lemma ACert.def_bm (h : ACert κ w) : BmW fun x => 1 - (1 / 3) * w1 (wS w) x := by
  have := (BmW.const 1).add ((BmW.const (-(1 / 3))).mul h.symm_bm)
  convert this using 2; ring
lemma BmW.indicator {u : W4 → ℂ} (h : BmW u) {A : Set W4} (hA : MeasurableSet A) : BmW (A.indicator u) := by
  obtain ⟨h1, C, hC⟩ := h
  refine ⟨h1.indicator hA, C, fun x => ?_⟩
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]; exact hC x
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact (norm_nonneg _).trans (hC x)

/-- Third step: the pairs of opposite vectors. -/
lemma ACert.pairs (h : ACert κ w) (S : SheetDec f (Gs f)) :
    κ / 3 * ((specF f).prod (specF f)).real {p | Mix p} ≤ (Quad S (O2.indicator fun y => 1 - (1 / 3) * w1 (wS w) y)).re := by
  have hb := h.def_bm.indicator O2_ms
  have h0 : ∀ i j s, O2.indicator (fun y => 1 - (1 / 3) * w1 (wS w) y) (qJ i j s) * S.D i j s = 0 := by
    intro i j s
    by_cases hD : S.D i j s = 0
    · rw [hD, mul_zero]
    · rw [Set.indicator_of_notMem, zero_mul]
      rintro ⟨h1, -, -⟩
      have h2 := pJ_sum i s
      have h3 : -(pJ i s).2 = - -(pJ i s).1 := h1
      exact (S.supp i j s hD).1 (by rw [← h2]; linear_combination -h3)
  rw [Quad]
  simp only [h0, integral_zero, Finset.sum_const_zero, add_zero]
  have hi : Integrable (fun p => O2.indicator (fun y => 1 - (1 / 3) * w1 (wS w) y) (qZ p)) ((specF f).prod (specF f)) := by
    obtain ⟨h1, C, hC⟩ := hb
    exact Integrable.of_bound (h1.comp qZ_meas).aestronglyMeasurable C (Eventually.of_forall fun p => hC _)
  rw [show (∫ p, O2.indicator (fun y => 1 - (1 / 3) * w1 (wS w) y) (qZ p) ∂((specF f).prod (specF f))).re = ∫ p, (O2.indicator (fun y => 1 - (1 / 3) * w1 (wS w) y) (qZ p)).re ∂((specF f).prod (specF f)) from (integral_re (𝕜 := ℂ) hi).symm]
  have h1 : κ / 3 * ((specF f).prod (specF f)).real {p | Mix p} = ∫ p, ({p | Mix p} : Set (ℂ × ℂ)).indicator (fun _ => κ / 3) p ∂((specF f).prod (specF f)) := by
    rw [integral_indicator Mix_ms, setIntegral_const, smul_eq_mul, mul_comm]
  rw [h1]
  refine integral_mono ((integrable_const _).indicator Mix_ms) hi.re fun p => ?_
  have h2 : qZ p ∈ O2 ↔ p ∈ {p | Mix p} := ⟨fun h => h.2.2, fun h => ⟨rfl, rfl, h⟩⟩
  by_cases hp : Mix p
  · simp only
    rw [Set.indicator_of_mem (s := {p | Mix p}) hp, Set.indicator_of_mem (h2.2 hp)]
    have h3 := h.c2 p.1 p.2 hp
    have h4 : w1 (wS w) (qZ p) = ((w p.1 (-p.1) p.2 (-p.2) + w p.1 p.2 (-p.1) (-p.2) + w p.1 (-p.2) (-p.1) p.2 : ℝ) : ℂ) := rfl
    rw [h4, h.opp p.1 (-p.1) _ _ (by ring)]
    have h5 : (1 - 1 / 3 * ((0 + w p.1 p.2 (-p.1) (-p.2) + w p.1 (-p.2) (-p.1) p.2 : ℝ) : ℂ)) = ((1 - 1 / 3 * (0 + w p.1 p.2 (-p.1) (-p.2) + w p.1 (-p.2) (-p.1) p.2) : ℝ) : ℂ) := by push_cast; ring
    rw [h5, ofReal_re]
    linarith
  · simp only
    rw [Set.indicator_of_notMem (s := {p | Mix p}) hp, Set.indicator_of_notMem (fun h' => hp (h2.1 h'))]; simp

/-- **The certificate principle** (abstract form of Proposition 4.2) -/
theorem ACert.principle (h : ACert κ w) (hr : star f = f) (hK : ∀ᵐ k ∂(specF f), k ∈ Kset) (S : SheetDec f (Gs f)) :
    (tau S Del4).re + κ * ((specF f).prod (specF f)).real {p | Mix p} ≤ (tau S Set.univ).re := by
  have bO := h.def_bm.indicator O2_ms
  have b1 := bO.comp (perm_meas p132)
  have b2 := bO.comp (perm_meas p1423)
  have bD := (BmW.const (-1)).mul (ind_bm Del4_ms)
  have bW := (BmW.const (1 / 3)).mul h.symm_bm
  have hU : BmW (Set.univ.indicator fun _ => (1 : ℂ)) := ind_bm MeasurableSet.univ
  have e := Quad_congr hK S (w := fun x => (Set.univ.indicator (fun _ => (1 : ℂ)) x) + (-1) * Del4.indicator (fun _ => (1 : ℂ)) x)
    (w' := fun x => (1 / 3) * w1 (wS w) x + ((O2.indicator (fun y => 1 - (1 / 3) * w1 (wS w) y) x
      + O2.indicator (fun y => 1 - (1 / 3) * w1 (wS w) y) fun i => x (p132 i)) + O2.indicator (fun y => 1 - (1 / 3) * w1 (wS w) y) fun i => x (p1423 i))) fun x hx => by
    beta_reduce
    rw [Set.indicator_of_mem (Set.mem_univ x)]
    refine Eq.trans ?_ (h.point x hx); ring
  rw [Quad_add S hU bD, Quad_smul S _ (ind_bm Del4_ms), Quad_add S bW ((bO.add b1).add b2), Quad_add S (bO.add b1) b2, Quad_add S bO b1,
    Quad_smul S _ h.symm_bm, h.symm hr S, Quad_perm hr S p132 bO, Quad_perm hr S p1423 bO] at e
  have h1 := h.nonneg S
  have h2 := h.pairs S
  have e' := congrArg Complex.re e
  change (tau S Set.univ + -1 * tau S Del4).re = _ at e'
  have e3 : (1 / 3 : ℂ) * (3 * Quad S (w1 w)) = Quad S (w1 w) := by ring
  rw [e3] at e'
  simp only [Complex.add_re, neg_mul, one_mul, Complex.neg_re] at e'
  linarith
end
end Dodecagonal
