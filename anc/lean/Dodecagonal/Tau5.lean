import Dodecagonal.Tau4
import Dodecagonal.ErgodicBound
import Dodecagonal.Sharp
import Mathlib.Tactic.IrreducibleDef

/-! # The part of `τ` on single stars (Lemma 3.2) -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace
open Rep
attribute [local irreducible] starSet M4 M2 at4

lemma Kset_ms : MeasurableSet Kset :=
  (measurableSet_eq_fun measurable_norm measurable_const).union (measurableSet_eq_fun measurable_norm measurable_const)
lemma starIdx_ms : Measurable starIdx := by
  unfold starIdx
  refine Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const) (by fun_prop) (by fun_prop)

/-- both vectors on the two circles and in different stars -/
def Mix (p : ℂ × ℂ) : Prop := p.1 ∈ Kset ∧ p.2 ∈ Kset ∧ starIdx p.1 ≠ starIdx p.2
/-- both vectors in the same star -/
def Same (p : ℂ × ℂ) : Prop := p.1 ∈ Kset ∧ p.2 ∈ Kset ∧ starIdx p.1 = starIdx p.2
lemma eqStar_ms : MeasurableSet {p : ℂ × ℂ | starIdx p.1 = starIdx p.2} :=
  measurableSet_eq_fun (starIdx_ms.comp measurable_fst) (starIdx_ms.comp measurable_snd)
lemma Mix_ms : MeasurableSet {p | Mix p} := (measurable_fst Kset_ms).inter ((measurable_snd Kset_ms).inter eqStar_ms.compl)
lemma Same_ms : MeasurableSet {p | Same p} := (measurable_fst Kset_ms).inter ((measurable_snd Kset_ms).inter eqStar_ms)

lemma exists_starI {k : ℂ} (hk : k ∈ Kset) : ∃ u : StarI, k ∈ starSet u ∧ starIdx k = u.1 := by
  have : ∃ u : StarI, u.1 = starIdx k := ⟨⟨starIdx k, by simpa using norm_starIdx hk⟩, rfl⟩
  obtain ⟨u, hu⟩ := this
  exact ⟨u, mem_starSet.2 ⟨hk, hu.symm⟩, hu.symm⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
  {f : Lp ℂ 4 P}

/-- the stars of positive mass -/
noncomputable def UU (f : Lp ℂ 4 P) : Set StarI := {u | specF f (starSet u : Set ℂ) ≠ 0}
lemma UU_countable (f : Lp ℂ 4 P) : (UU f).Countable := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := specF f) (As := fun u : StarI => (starSet u : Set ℂ))
    (fun u => (starSet u).measurableSet) (fun u v huv => by
      simpa [Function.onFun] using KField.starSet_disjoint huv)
  refine h.mono fun u hu => ?_
  exact pos_iff_ne_zero.2 hu

/-- the generic pairs -/
noncomputable def Gs (f : Lp ℂ 4 P) : Set (ℂ × ℂ) := {p | Mix p} ∪ ⋃ u ∈ UU f, ((starSet u : Set ℂ) ×ˢ (starSet u : Set ℂ))
lemma Gs_ms (f : Lp ℂ 4 P) : MeasurableSet (Gs f) :=
  Mix_ms.union (MeasurableSet.biUnion (UU_countable f) fun u _ => (starSet u).measurableSet.prod (starSet u).measurableSet)
lemma Gs_K {p : ℂ × ℂ} (h : p ∈ Gs f) : p.1 ∈ Kset ∧ p.2 ∈ Kset := by
  rcases h with h | h
  · exact ⟨h.1, h.2.1⟩
  · simp only [Set.mem_iUnion] at h
    obtain ⟨u, _, h⟩ := h
    exact ⟨(mem_starSet.1 h.1).1, (mem_starSet.1 h.2).1⟩
lemma Gs_same {p : ℂ × ℂ} (h : p ∈ Gs f) (h' : starIdx p.1 = starIdx p.2) : ∃ u ∈ UU f, starIdx p.1 = u.1 := by
  rcases h with h | h
  · exact absurd h' h.2.2
  · simp only [Set.mem_iUnion] at h
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, (mem_starSet.1 h.1).2⟩

lemma Gs_null (hK : ∀ᵐ k ∂(specF f), k ∈ Kset) : ((specF f).prod (specF f)) (Gs f)ᶜ = 0 := by
  rw [Measure.prod_apply (Gs_ms f).compl, lintegral_eq_zero_iff (measurable_measure_prodMk_left (Gs_ms f).compl)]
  filter_upwards [hK] with k hk
  obtain ⟨u, hu, hu'⟩ := exists_starI hk
  have h1 : Prod.mk k ⁻¹' (Gs f)ᶜ ⊆ Ksetᶜ ∪ {l | l ∈ starSet u ∧ u ∉ UU f} := by
    intro l hl
    by_cases hlK : l ∈ Kset
    · right
      have h2 : (k, l) ∉ Gs f := hl
      by_cases hs : starIdx k = starIdx l
      · have h3 : l ∈ starSet u := mem_starSet.2 ⟨hlK, by rw [← hs, hu']⟩
        refine ⟨h3, fun h4 => h2 (Or.inr ?_)⟩
        simp only [Set.mem_iUnion]
        exact ⟨u, h4, hu, h3⟩
      · exact absurd (Or.inl ⟨hk, hlK, hs⟩) h2
    · exact Or.inl hlK
  refine le_antisymm ((measure_mono h1).trans ((measure_union_le _ _).trans ?_)) zero_le
  have h2 : specF f Ksetᶜ = 0 := ae_iff.1 hK
  rw [h2, zero_add]
  by_cases h3 : u ∈ UU f
  · simp [h3]
  · have h4 : specF f (starSet u : Set ℂ) = 0 := by simpa [UU] using h3
    simpa [h3] using h4.le

variable [ErgodicVAdd ℂ Ω P]
theorem exists_dec (hr : star f = f) (hK : ∀ᵐ k ∂(specF f), k ∈ Kset) : Nonempty (SheetDec f (Gs f)) := by
  obtain ⟨g, hg⟩ := exists_kfield hr hK
  exact exists_sheetDec hg (Gs_ms f) (Gs_null hK)

/-- the quadruples seen by `τ` -/
structure Sup (f : Lp ℂ 4 P) (x : W4) : Prop where
  K : ∀ i, x i ∈ Kset
  sum : x 0 + x 1 + x 2 + x 3 = 0
  star : (∀ i, starIdx (x i) = starIdx (x 0)) → ∃ u ∈ UU f, starIdx (x 0) = u.1

lemma neg_K {k : ℂ} (h : k ∈ Kset) : -k ∈ Kset := neg_mem_K_iff.2 h
lemma Sup.qZ {p : ℂ × ℂ} (h : p ∈ Gs f) : Sup f (qZ p) := by
  refine ⟨fun i => ?_, by simp [Dodecagonal.qZ], fun h' => Gs_same h (h' 2).symm⟩
  fin_cases i
  · exact (Gs_K h).1
  · exact neg_K (Gs_K h).1
  · exact (Gs_K h).2
  · exact neg_K (Gs_K h).2
lemma Sup.qJ {i j : SJ} {s : ℂ} (hi : pJ i s ∈ Gs f) (hj : pJ j s ∈ Gs f) : Sup f (qJ i j s) := by
  have h1 := pJ_sum i s
  have h2 := pJ_sum j s
  refine ⟨fun l => ?_, ?_, fun h => ?_⟩
  · fin_cases l
    · exact neg_K (Gs_K hi).1
    · exact neg_K (Gs_K hi).2
    · exact (Gs_K hj).1
    · exact (Gs_K hj).2
  · simp only [Dodecagonal.qJ, Matrix.cons_val]
    linear_combination h2 - h1
  · have h3 := h 1
    simp only [Dodecagonal.qJ, Matrix.cons_val, starIdx_neg] at h3 ⊢
    exact Gs_same hi h3.symm

lemma Quad_congr (hK : ∀ᵐ k ∂(specF f), k ∈ Kset) (S : SheetDec f (Gs f)) {w w' : W4 → ℂ} (h : ∀ x, Sup f x → w x = w' x) : Quad S w = Quad S w' := by
  unfold Quad
  congr 1
  · refine integral_congr_ae ?_
    have : ∀ᵐ p ∂((specF f).prod (specF f)), p ∈ Gs f := ae_iff.2 (Gs_null hK)
    filter_upwards [this] with p hp
    exact h _ (Sup.qZ hp)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases h0 : S.D i j s = 0
    · simp [h0]
    · simp only [h _ (Sup.qJ (S.supp i j s h0).2.1 (S.supp i j s h0).2.2)]

lemma Quad_add (S : SheetDec f (Gs f)) {w w' : W4 → ℂ} (h : BmW w) (h' : BmW w') : Quad S (fun x => w x + w' x) = Quad S w + Quad S w' := by
  obtain ⟨M, K, h1, h2, h3⟩ := exists_tau S
  rw [← h3 _ h, ← h3 _ h', ← h3 _ (h.add h'), ← integral_add (h.int h2) (h'.int h2)]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)
lemma Quad_smul (S : SheetDec f (Gs f)) (c : ℂ) {w : W4 → ℂ} (h : BmW w) : Quad S (fun x => c * w x) = c * Quad S w := by
  obtain ⟨M, K, h1, h2, h3⟩ := exists_tau S
  rw [← h3 _ h, ← h3 _ ((BmW.const c).mul h), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)
lemma Quad_fsum (S : SheetDec f (Gs f)) {ι : Type*} (s : Finset ι) {w : ι → W4 → ℂ} (h : ∀ i ∈ s, BmW (w i)) :
    BmW (fun x => ∑ i ∈ s, w i x) ∧ Quad S (fun x => ∑ i ∈ s, w i x) = ∑ i ∈ s, Quad S (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨BmW.const 0, ?_⟩
    have := Quad_smul S 0 (BmW.const 0)
    simpa using this
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨(h i (Finset.mem_insert_self _ _)).add h1.1, by rw [Quad_add S (h i (Finset.mem_insert_self _ _)) h1.1, h1.2]⟩

/-- the complex number `τ(A)` -/
noncomputable def tau (S : SheetDec f (Gs f)) (A : Set W4) : ℂ := Quad S (A.indicator fun _ => 1)
lemma ind_bm {A : Set W4} (hA : MeasurableSet A) : BmW (A.indicator fun _ => (1 : ℂ)) :=
  ⟨measurable_const.indicator hA, 1, fun x => by by_cases h : x ∈ A <;> simp [h]⟩
/-- `τ` is a complex measure -/
lemma tau_iUnion (S : SheetDec f (Gs f)) {ι : Type*} [Countable ι] {A : ι → Set W4} (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    HasSum (fun i => tau S (A i)) (tau S (⋃ i, A i)) := by
  obtain ⟨M, K, h1, h2, h3⟩ := exists_tau S
  have key : ∀ B, MeasurableSet B → tau S B = ∫ x in B, K x ∂M := by
    intro B hB
    rw [tau, ← h3 _ (ind_bm hB), ← integral_indicator hB]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h : x ∈ B <;> simp [h]
  simp only [key _ (hA _), key _ (MeasurableSet.iUnion hA)]
  exact hasSum_integral_iUnion hA hd h2.integrableOn

/-- the quadruples in the star `u` -/
noncomputable irreducible_def BB4 (u : StarI) : Finset W4 := Fintype.piFinset fun _ => starSet u
lemma mem_BB4 {u : StarI} {x : W4} : x ∈ (BB4 u : Set W4) ↔ ∀ i, x i ∈ starSet u := by
  rw [Finset.mem_coe, BB4_def]; exact Fintype.mem_piFinset

lemma BB4_disj {u v : StarI} (huv : u ≠ v) : Disjoint (BB4 u : Set W4) (BB4 v : Set W4) := by
  refine Set.disjoint_left.2 fun x hx hy => ?_
  have h2 := (mem_starSet.1 (mem_BB4.1 hx 0)).2
  have h3 := (mem_starSet.1 (mem_BB4.1 hy 0)).2
  exact huv (Subtype.ext (h2.symm.trans h3))

lemma sum_pi4 (S : Finset ℂ) (F : W4 → ℂ) : ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => S), F x = ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, F ![k, l, m, n] := by
  have e : ∑ p ∈ S ×ˢ (S ×ˢ (S ×ˢ S)), F ![p.1, p.2.1, p.2.2.1, p.2.2.2] = ∑ k ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, F ![k, l, m, n] := by
    simp only [Finset.sum_product]
  rw [← e]
  refine Finset.sum_nbij' (fun x => (x 0, x 1, x 2, x 3)) (fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h := Fintype.mem_piFinset.1 hx
    simp only [Finset.mem_product]; exact ⟨h 0, h 1, h 2, h 3⟩
  · intro p hp
    simp only [Finset.mem_product] at hp
    refine Fintype.mem_piFinset.2 fun i => ?_
    fin_cases i
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2.1
    · exact hp.2.2.2
  · intro x _; funext i; fin_cases i <;> rfl
  · intro p _; rfl
  · intro x _; congr 1; funext i; fin_cases i <;> rfl

/-- the values of `τ` at points -/
lemma tau_point (hr : star f = f) (hK : ∀ᵐ k ∂(specF f), k ∈ Kset) (S : SheetDec f (Gs f)) {a : ℂ → ℂ} (ha : IsAmp f a) (x : W4) :
    tau S {x} = if x 0 + x 1 + x 2 + x 3 = 0 then a (x 0) * a (x 1) * a (x 2) * a (x 3) else 0 := by
  split_ifs with h
  · rw [tau, Quad_point hr, ha.four _ _ _ _ h]
    simp only [Fin.prod_univ_four]
  · rw [tau, Quad_congr hK S (w' := fun _ => 0 * 1), Quad_smul S 0 (BmW.const 1), zero_mul]
    intro y hy
    rw [Set.indicator_of_notMem, zero_mul]
    rintro rfl
    exact h hy.sum

lemma fin_ms (B : Finset W4) : MeasurableSet (B : Set W4) := B.finite_toSet.measurableSet
lemma fin_ind (B : Finset W4) : ((B : Set W4).indicator fun _ => (1 : ℂ)) = fun x => ∑ y ∈ B, ({y} : Set W4).indicator (fun _ => 1) x := by
  classical
  funext x
  by_cases h : x ∈ B
  · rw [Set.indicator_of_mem (Finset.mem_coe.2 h), Finset.sum_eq_single x]
    · rw [Set.indicator_of_mem (Set.mem_singleton x)]
    · intro y _ hy; exact Set.indicator_of_notMem (fun h => hy (Set.mem_singleton_iff.1 h).symm) _
    · intro h'; exact absurd h h'
  · rw [Set.indicator_of_notMem (fun h' => h (Finset.mem_coe.1 h')), Finset.sum_eq_zero]
    intro y hy
    refine Set.indicator_of_notMem (fun h' => ?_) _
    rw [Set.mem_singleton_iff] at h'
    rw [h'] at h; exact h hy

lemma tau_star (hr : star f = f) (hK : ∀ᵐ k ∂(specF f), k ∈ Kset) (S : SheetDec f (Gs f)) {a : ℂ → ℂ} (ha : IsAmp f a) (u : StarI) :
    tau S (BB4 u : Set W4) = M4 (starSet u) a := by
  rw [tau, fin_ind, (Quad_fsum S _ fun y _ => ind_bm (measurableSet_singleton y)).2]
  have h1 : ∀ y, Quad S (({y} : Set W4).indicator fun _ => 1) = _ := fun y => tau_point hr hK S ha y
  simp only [h1]
  rw [BB4_def, sum_pi4, M4]
  rfl

/-- the quadruples with all four vectors in one star -/
def Del4 : Set W4 := {x | (∀ i, x i ∈ Kset) ∧ ∀ i, starIdx (x i) = starIdx (x 0)}
lemma Del4_ms : MeasurableSet Del4 := by
  have : Del4 = (⋂ i, (fun x : W4 => x i) ⁻¹' Kset) ∩ ⋂ i, {x : W4 | starIdx (x i) = starIdx (x 0)} := by
    ext x; simp [Del4]
  rw [this]
  exact (MeasurableSet.iInter fun i => measurable_pi_apply i Kset_ms).inter
    (MeasurableSet.iInter fun i => measurableSet_eq_fun (starIdx_ms.comp (measurable_pi_apply i)) (starIdx_ms.comp (measurable_pi_apply 0)))

lemma M2_mass {a : ℂ → ℂ} (ha : IsAmp f a) (u : StarI) : M2 (starSet u) a = (specF f).real (starSet u : Set ℂ) := by
  rw [M2, ← sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ha.norm, incl_at4, Rep.norm_atom_sq]; rfl
lemma amp_UU {a : ℂ → ℂ} (ha : IsAmp f a) {u : StarI} (hu : u ∉ UU f) : ∀ k ∈ starSet u, a k = 0 := by
  refine M2_eq_zero ?_
  rw [M2_mass ha]
  have h4 : specF f (starSet u : Set ℂ) = 0 := by simpa [UU] using hu
  simp [Measure.real, h4]

lemma Sup.mem_iff {x : W4} (hx : Sup f x) : x ∈ (⋃ u : UU f, (BB4 u.1 : Set W4)) ↔ x ∈ Del4 := by
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨u, hu⟩
    have h4 := fun i => mem_starSet.1 (mem_BB4.1 hu i)
    exact ⟨hx.K, fun i => (h4 i).2.trans (h4 0).2.symm⟩
  · intro h4
    obtain ⟨u, hu, hu'⟩ := hx.star h4.2
    exact ⟨⟨u, hu⟩, mem_BB4.2 fun i => mem_starSet.2 ⟨hx.K i, (h4.2 i).trans hu'⟩⟩
lemma tau_congr (hK : ∀ᵐ k ∂(specF f), k ∈ Kset) (S : SheetDec f (Gs f)) {A B : Set W4} (h : ∀ x, Sup f x → (x ∈ A ↔ x ∈ B)) : tau S A = tau S B := by
  refine Quad_congr hK S fun x hx => ?_
  by_cases h' : x ∈ B
  · rw [Set.indicator_of_mem h', Set.indicator_of_mem ((h x hx).2 h')]
  · rw [Set.indicator_of_notMem h', Set.indicator_of_notMem (fun h'' => h' ((h x hx).1 h''))]
lemma M4_zero {a : ℂ → ℂ} {A : Finset ℂ} (h : ∀ k ∈ A, a k = 0) : M4 A a = 0 := by
  rw [M4]
  exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => by simp [h k hk]

/-- **Lemma 3.2 (c)** -/
theorem lemma_3_2_c' (hr : star f = f) (hK : ∀ᵐ k ∂(specF f), k ∈ Kset) (S : SheetDec f (Gs f)) {a : ℂ → ℂ} (ha : IsAmp f a) :
    HasSum (fun u : StarI => M4 (starSet u) a) (tau S Del4) := by
  have hc : Countable (UU f) := (UU_countable f).to_subtype
  have h1 := tau_iUnion S (A := fun u : UU f => (BB4 u.1 : Set W4)) (fun u => fin_ms _) (fun u v huv => BB4_disj fun h => huv (Subtype.ext h))
  rw [tau_congr hK S (B := Del4) fun x hx => hx.mem_iff] at h1
  have h2 : (fun u : UU f => tau S (BB4 u.1 : Set W4)) = (fun u => M4 (starSet u) a) ∘ ((↑) : UU f → StarI) := by
    funext u
    rw [Function.comp_apply]; exact tau_star hr hK S ha u.1
  rw [h2] at h1
  refine (hasSum_subtype_iff_of_support_subset ?_).1 h1
  intro u hu
  by_contra h
  exact hu (M4_zero (amp_UU ha h))

/-- the mass of the pairs in one star -/
theorem same_mass (hK : ∀ᵐ k ∂(specF f), k ∈ Kset) {a : ℂ → ℂ} (ha : IsAmp f a) :
    HasSum (fun u : StarI => M2 (starSet u) a ^ 2) (((specF f).prod (specF f)).real {p | Same p}) := by
  have hc : Countable (UU f) := (UU_countable f).to_subtype
  set A : UU f → Set (ℂ × ℂ) := fun u => (starSet u.1 : Set ℂ) ×ˢ (starSet u.1 : Set ℂ) with hA
  have hAm : ∀ u, MeasurableSet (A u) := fun u => (starSet u.1).measurableSet.prod (starSet u.1).measurableSet
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro u v huv
    refine Set.disjoint_left.2 fun x hx hy => ?_
    exact huv (Subtype.ext (Subtype.ext ((mem_starSet.1 hx.1).2.symm.trans (mem_starSet.1 hy.1).2)))
  have h1 := hasSum_integral_iUnion (μ := (specF f).prod (specF f)) (f := fun _ => (1 : ℝ)) hAm hd (integrable_const 1).integrableOn
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
  have h2 : ((specF f).prod (specF f)).real (⋃ u, A u) = ((specF f).prod (specF f)).real {p | Same p} := by
    refine measureReal_congr ?_
    have : ∀ᵐ p ∂((specF f).prod (specF f)), p ∈ Gs f := ae_iff.2 (Gs_null hK)
    filter_upwards [this] with p hp
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨u, hu⟩ := Set.mem_iUnion.1 h
      exact ⟨(Gs_K hp).1, (Gs_K hp).2, (mem_starSet.1 hu.1).2.trans (mem_starSet.1 hu.2).2.symm⟩
    · obtain ⟨u, hu, hu'⟩ := Gs_same hp h.2.2
      exact Set.mem_iUnion.2 ⟨⟨u, hu⟩, mem_starSet.2 ⟨h.1, hu'⟩, mem_starSet.2 ⟨h.2.1, h.2.2.symm.trans hu'⟩⟩
  rw [h2] at h1
  have h3 : (fun u : UU f => ((specF f).prod (specF f)).real (A u)) = (fun u => M2 (starSet u) a ^ 2) ∘ ((↑) : UU f → StarI) := by
    funext u
    simp only [Function.comp, hA, M2_mass ha, measureReal_prod_prod, sq]
  rw [h3] at h1
  refine (hasSum_subtype_iff_of_support_subset ?_).1 h1
  intro u hu
  by_contra h
  refine hu ?_
  have : M2 (starSet u) a = 0 := by
    rw [M2]; exact Finset.sum_eq_zero fun k hk => by simp [amp_UU ha h k hk]
  simp only [this]; norm_num

/-- **Lemma 3.2 (b)** -/
theorem lemma_3_2_b' (hK : ∀ᵐ k ∂(specF f), k ∈ Kset) {a : ℂ → ℂ} (ha : IsAmp f a) :
    (‖incl P f‖ ^ 2) ^ 2 - ∑' u : StarI, M2 (starSet u) a ^ 2 = ((specF f).prod (specF f)).real {p | Mix p} := by
  rw [(same_mass hK ha).tsum_eq, ← (R2 P).spec_univ]
  have h1 : ((specF f).prod (specF f)).real Set.univ = ((specF f).prod (specF f)).real {p | Mix p} + ((specF f).prod (specF f)).real {p | Same p} := by
    have hd : Disjoint {p | Mix p} {p | Same p} := Set.disjoint_left.2 fun p h h' => h.2.2 h'.2.2
    rw [← measureReal_union hd Same_ms]
    refine measureReal_congr ?_
    have : ∀ᵐ p ∂((specF f).prod (specF f)), p ∈ Gs f := ae_iff.2 (Gs_null hK)
    filter_upwards [this] with p hp
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    by_cases h : starIdx p.1 = starIdx p.2
    · exact Or.inr ⟨(Gs_K hp).1, (Gs_K hp).2, h⟩
    · exact Or.inl ⟨(Gs_K hp).1, (Gs_K hp).2, h⟩
  have h2 : ((specF f).prod (specF f)).real Set.univ = (specF f).real Set.univ ^ 2 := by
    rw [← Set.univ_prod_univ, measureReal_prod_prod, sq]
  have h3 : ((R2 P).spec (incl P f)).real Set.univ = (specF f).real Set.univ := rfl
  rw [h3, ← h2, h1]; ring
end
end Dodecagonal
