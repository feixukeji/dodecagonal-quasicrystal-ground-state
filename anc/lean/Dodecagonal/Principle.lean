import Dodecagonal.Tau9

/-! # Proposition 4.2: the certificate principle in the form of the paper -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
attribute [local irreducible] starSet M4 M2 M3 at4

/-- The types of a pair: both short, both long, or one short and one long, the short one to the left or to the right of the sum. -/
inductive PT | SS | LL | SLp | SLm
  deriving DecidableEq, Fintype

/-- `det(s, k)` -/
noncomputable def crsP (s k : ℂ) : ℝ := s.re * k.im - s.im * k.re

open Classical in
/-- the type of the pair `{k, l}` -/
noncomputable def typ (k l : ℂ) : PT :=
  if ‖k‖ = 1 ∧ ‖l‖ = 1 then .SS else if ‖k‖ = q ∧ ‖l‖ = q then .LL
  else if 0 ≤ crsP (k + l) (if ‖k‖ = 1 then k else l) then .SLp else .SLm

/-- the types with sum `s` whose pair exists and is mixed -/
def Tset (s : ℂ) : Set PT := {T | ∃ k l, k + l = s ∧ Mix (k, l) ∧ typ k l = T}

open Classical in
/-- the value `V_π` of the splitting `{k₁, k₂}, {k₃, k₄}` -/
noncomputable def Vp (G : ℝ → PT → PT → ℝ) (k₁ k₂ k₃ k₄ : ℂ) : ℝ :=
  if k₁ + k₂ ≠ 0 ∧ Mix (k₁, k₂) ∧ Mix (k₃, k₄) then G ‖k₁ + k₂‖ (typ (-k₃) (-k₄)) (typ k₁ k₂) else 0

/-- the hypotheses of Proposition 4.2 on the matrices `G(s)`, which depend only on `|s|` -/
structure GCert (κ : ℝ) (G : ℝ → PT → PT → ℝ) : Prop where
  meas : ∀ T T', Measurable fun r => G r T T'
  bdd : ∃ C : ℝ, ∀ r T T', |G r T T'| ≤ C
  symm : ∀ r T T', G r T T' = G r T' T
  diag : ∀ r, G r .SLp .SLp = G r .SLm .SLm
  /-- (C1): the matrix indexed by the types in `Tset s` is positive semidefinite -/
  c1 : ∀ s : ℂ, s ≠ 0 → ∀ x : PT → ℝ, (∀ T, T ∉ Tset s → x T = 0) → 0 ≤ ∑ T, ∑ T', x T * G ‖s‖ T T' * x T'
  /-- (C2) -/
  c2 : ∀ k l, Mix (k, l) → G ‖k + l‖ (typ k l) (typ k l) + G ‖k - l‖ (typ k l) (typ k l) ≤ 3 - κ
  /-- (C3) -/
  c3 : ∀ k₁ k₂ k₃ k₄, k₁ ∈ Kset → k₂ ∈ Kset → k₃ ∈ Kset → k₄ ∈ Kset → k₁ + k₂ + k₃ + k₄ = 0 → k₁ + k₂ ≠ 0 → k₁ + k₃ ≠ 0 → k₁ + k₄ ≠ 0 →
    ¬ (starIdx k₂ = starIdx k₁ ∧ starIdx k₃ = starIdx k₁ ∧ starIdx k₄ = starIdx k₁) →
    Vp G k₁ k₂ k₃ k₄ + Vp G k₁ k₃ k₂ k₄ + Vp G k₁ k₄ k₂ k₃ = 3

lemma typ_comm {k l : ℂ} (hk : k ∈ Kset) (hl : l ∈ Kset) : typ k l = typ l k := by
  unfold typ
  rcases hk with hk | hk <;> rcases hl with hl | hl <;> simp [hk, hl, q_ne_one, q_ne_one.symm, add_comm]

lemma Mix.symm {k l : ℂ} (h : Mix (k, l)) : Mix (l, k) := ⟨h.2.1, h.1, fun h' => h.2.2 h'.symm⟩
lemma mix_neg {k l : ℂ} : Mix (-k, -l) ↔ Mix (k, l) := by
  unfold Mix; simp only [neg_mem_K_iff, starIdx_neg]
lemma mix_neg_right {k l : ℂ} : Mix (k, -l) ↔ Mix (k, l) := by
  unfold Mix; simp only [neg_mem_K_iff, starIdx_neg]

/-- the diagonal entry only depends on the lengths -/
lemma GCert.diag_eq {κ : ℝ} {G : ℝ → PT → PT → ℝ} (h : GCert κ G) (r : ℝ) {k l : ℂ} (hk : k ∈ Kset) (hl : l ∈ Kset) :
    G r (typ k (-l)) (typ k (-l)) = G r (typ k l) (typ k l) := by
  have hd := h.diag r
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · simp [typ, hk, hl]
  · unfold typ
    simp only [hk, hl, norm_neg, q_ne_one, q_ne_one.symm, and_false, false_and, if_false, if_true]
    split_ifs <;> simp [hd]
  · unfold typ
    simp only [hk, hl, norm_neg, q_ne_one, q_ne_one.symm, and_false, false_and, if_false]
    split_ifs <;> simp [hd]
  · simp [typ, hk, hl]

lemma crs_ms : Measurable fun p : ℂ × ℂ => crsP p.1 p.2 := by unfold crsP; fun_prop
lemma typ_ms (T : PT) : MeasurableSet {p : ℂ × ℂ | typ p.1 p.2 = T} := by
  classical
  have h1 : MeasurableSet {p : ℂ × ℂ | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1} := (measurable_fst (nr_ms 1)).inter (measurable_snd (nr_ms 1))
  have h2 : MeasurableSet {p : ℂ × ℂ | ‖p.1‖ = q ∧ ‖p.2‖ = q} := (measurable_fst (nr_ms q)).inter (measurable_snd (nr_ms q))
  have h3 : Measurable fun p : ℂ × ℂ => if ‖p.1‖ = 1 then p.1 else p.2 := Measurable.ite (measurable_fst (nr_ms 1)) measurable_fst measurable_snd
  have h4 : Measurable fun p : ℂ × ℂ => crsP (p.1 + p.2) (if ‖p.1‖ = 1 then p.1 else p.2) := crs_ms.comp ((measurable_fst.add measurable_snd).prodMk h3)
  have h5 : MeasurableSet {p : ℂ × ℂ | 0 ≤ crsP (p.1 + p.2) (if ‖p.1‖ = 1 then p.1 else p.2)} := measurableSet_le measurable_const h4
  letI : MeasurableSpace PT := ⊤
  have h6 : Measurable fun p : ℂ × ℂ => typ p.1 p.2 := by
    have e : (fun p : ℂ × ℂ => typ p.1 p.2) = fun p => if ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 then PT.SS else if ‖p.1‖ = q ∧ ‖p.2‖ = q then .LL
        else if 0 ≤ crsP (p.1 + p.2) (if ‖p.1‖ = 1 then p.1 else p.2) then .SLp else .SLm := by
      funext p; unfold typ; congr
    rw [e]
    exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const (Measurable.ite h5 measurable_const measurable_const))
  exact h6 (MeasurableSpace.measurableSet_top (s := {T}))

theorem GCert.acert {κ : ℝ} {G : ℝ → PT → PT → ℝ} (h : GCert κ G) : ACert κ (Vp G) where
  meas := by
    classical
    have p1 : Measurable fun x : W4 => (x 0, x 1) := (measurable_pi_apply (0 : Fin 4)).prodMk (measurable_pi_apply (1 : Fin 4))
    have p2 : Measurable fun x : W4 => (x 2, x 3) := (measurable_pi_apply (2 : Fin 4)).prodMk (measurable_pi_apply (3 : Fin 4))
    have p3 : Measurable fun x : W4 => (-x 2, -x 3) := (measurable_pi_apply (2 : Fin 4)).neg.prodMk (measurable_pi_apply (3 : Fin 4)).neg
    have hs : Measurable fun x : W4 => x 0 + x 1 := (measurable_pi_apply (0 : Fin 4)).add (measurable_pi_apply (1 : Fin 4))
    have c1 : MeasurableSet {x : W4 | x 0 + x 1 ≠ 0 ∧ Mix (x 0, x 1) ∧ Mix (x 2, x 3)} :=
      (measurableSet_eq_fun hs measurable_const).compl.inter ((p1 Mix_ms).inter (p2 Mix_ms))
    have e : (fun x : W4 => Vp G (x 0) (x 1) (x 2) (x 3)) = fun x => if x 0 + x 1 ≠ 0 ∧ Mix (x 0, x 1) ∧ Mix (x 2, x 3) then
        ∑ T, ∑ T', if typ (-x 2) (-x 3) = T then (if typ (x 0) (x 1) = T' then G ‖x 0 + x 1‖ T T' else 0) else 0 else 0 := by
      funext x
      unfold Vp
      split_ifs <;> simp
    rw [e]
    refine Measurable.ite c1 (Finset.measurable_fun_sum _ fun T _ => Finset.measurable_fun_sum _ fun T' _ => ?_) measurable_const
    exact Measurable.ite (p3 (typ_ms T)) (Measurable.ite (p1 (typ_ms T')) ((h.meas T T').comp hs.norm) measurable_const) measurable_const
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    refine ⟨C, fun x => ?_⟩
    unfold Vp
    split_ifs
    · exact hC _ _ _
    · rw [abs_zero]; exact (abs_nonneg _).trans (hC 0 .SS .SS)
  swap34 := fun k l m n => by
    unfold Vp
    by_cases hc : k + l ≠ 0 ∧ Mix (k, l) ∧ Mix (m, n)
    · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, hc.2.2.symm⟩, typ_comm (neg_K hc.2.2.2.1) (neg_K hc.2.2.1)]
    · rw [if_neg hc, if_neg fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.symm⟩]
  swap12 := fun k l m n => by
    unfold Vp
    by_cases hc : k + l ≠ 0 ∧ Mix (k, l) ∧ Mix (m, n)
    · rw [if_pos hc, if_pos ⟨by rw [add_comm]; exact hc.1, hc.2.1.symm, hc.2.2⟩, typ_comm hc.2.1.2.1 hc.2.1.1, add_comm l k]
    · rw [if_neg hc, if_neg fun h' => hc ⟨by rw [add_comm]; exact h'.1, h'.2.1.symm, h'.2.2⟩]
  opp := fun k l m n h' => by unfold Vp; rw [if_neg fun hc => hc.1 h']
  tied := fun k l m n _ _ h' => by unfold Vp; rw [if_neg fun hc => hc.2.1.2.2 h']
  c1 := fun s hs p hp => by
    classical
    have e : ∀ i j, Vp G (p i).1 (p i).2 (-(p j).1) (-(p j).2) = if Mix (p i) ∧ Mix (p j) then G ‖s‖ (typ (p j).1 (p j).2) (typ (p i).1 (p i).2) else 0 := by
      intro i j
      unfold Vp
      rw [hp i, neg_neg, neg_neg]
      by_cases hc : Mix (p i) ∧ Mix (p j)
      · rw [if_pos hc, if_pos ⟨hs, hc.1, mix_neg.2 hc.2⟩]
      · rw [if_neg hc, if_neg fun h' => hc ⟨h'.2.1, mix_neg.1 h'.2.2⟩]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, e, h.symm ‖s‖ (typ (p i).1 (p i).2), and_comm]
    · set y : PT → ℝ := fun T => ∑ i, if Mix (p i) ∧ typ (p i).1 (p i).2 = T then x i else 0 with hy
      have h1 := h.c1 s hs y fun T hT => Finset.sum_eq_zero fun i _ => if_neg fun h' => hT ⟨_, _, hp i, h'.1, h'.2⟩
      have h2 : ∑ T, ∑ T', y T * G ‖s‖ T T' * y T' = ∑ i, ∑ j, x i * Vp G (p i).1 (p i).2 (-(p j).1) (-(p j).2) * x j := by
        have h3 : ∀ g : PT → ℝ, ∑ T, y T * g T = ∑ i, if Mix (p i) then x i * g (typ (p i).1 (p i).2) else 0 := by
          intro g
          simp only [hy, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hm : Mix (p i)
          · simp [hm]
          · simp [hm]
        have h4 : ∀ T, ∑ T', y T * G ‖s‖ T T' * y T' = y T * ∑ T', y T' * G ‖s‖ T T' := fun T => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T' _ => by ring
        simp only [h4]
        rw [h3]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h3]
        by_cases hm : Mix (p i)
        · rw [if_pos hm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [e, h.symm]
          by_cases hm' : Mix (p j)
          · rw [if_pos hm', if_pos ⟨hm, hm'⟩]; ring
          · rw [if_neg hm', if_neg fun h' => hm' h'.2]; ring
        · rw [if_neg hm]
          exact (Finset.sum_eq_zero fun j _ => by rw [e, if_neg fun h' => hm h'.1]; ring).symm
      have h5 : star x ⬝ᵥ (Matrix.of fun i j => Vp G (p i).1 (p i).2 (-(p j).1) (-(p j).2)).mulVec x = ∑ i, ∑ j, x i * Vp G (p i).1 (p i).2 (-(p j).1) (-(p j).2) * x j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply, Pi.star_apply, star_trivial, mul_assoc]
      rw [h5, ← h2]; exact h1
  c2 := fun k l hm => by
    have h1 := h.c2 k l hm
    have a : Vp G k l (-k) (-l) = G ‖k + l‖ (typ k l) (typ k l) := by
      unfold Vp; rw [if_pos ⟨hm.neg_ne.1, hm, mix_neg.2 hm⟩, neg_neg, neg_neg]
    have b : Vp G k (-l) (-k) l = G ‖k - l‖ (typ k l) (typ k l) := by
      have h2 : Mix (-k, l) := by rw [← neg_neg l, mix_neg, mix_neg_right]; exact hm
      unfold Vp; rw [if_pos ⟨hm.neg_ne.2, mix_neg_right.2 hm, h2⟩, neg_neg, ← sub_eq_add_neg, h.diag_eq _ hm.1 hm.2.1]
    rw [a, b]; exact h1
  c3 := fun k l m n hg => h.c3 k l m n hg.h1 hg.h2 hg.h3 hg.h4 hg.sum hg.n2 hg.n3 hg.n4 hg.star

/-- **Proposition 4.2** (the certificate principle): if there are matrices `G(s)` with (C1), (C2), (C3), then the inequality between
stars holds with the constant `κ` for every ergodic field with `Lφ = 0`. -/
theorem proposition_4_2 {κ : ℝ} {G : ℝ → PT → PT → ℝ} (h : GCert κ G)
    {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [VAddInvariantMeasure ℂ Ω P] [ErgodicVAdd ℂ Ω P] {f : Ω → ℝ} (hf : MemLp f 4 P) (hs : SharpField P f) :
    ∀ᵐ ω ∂P, Summable (fun u : StarI => (M4 (starSet u) (ampl (toL4 hf) ω)).re) ∧
      ∑' u : StarI, (M4 (starSet u) (ampl (toL4 hf) ω)).re
        + κ * ((∫ ω, f ω ^ 2 ∂P) ^ 2 - ∑' u : StarI, M2 (starSet u) (ampl (toL4 hf) ω) ^ 2) ≤ ∫ ω, f ω ^ 4 ∂P :=
  h.acert.field hf hs
end Dodecagonal
