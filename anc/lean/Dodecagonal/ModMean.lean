import Dodecagonal.ModField

/-! # The energy of the part near the star -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Rep OneStar
open scoped SchwartzMap InnerProductSpace ENNReal

namespace Dat
variable {M t₁ : ℝ}

lemma prod_rp {n : ℕ} (d : Fin (n + 1) → Fin 24) (D : Dat.{u} M t₁) : Rp (lev n (toC (∑ j, Dvec (d j)))) ((∏ j, V M t₁ (d j)) D) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_one, Fin.sum_univ_one]; exact V_rp _ D
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, toC_add]
    exact rp_lev_mul (ih _) (V_rp _ D)

lemma mean_zero {n : ℕ} (hn : n ≤ 3) (d : Fin (n + 1) → Fin 24) (h : ∑ j, Dvec (d j) ≠ 0) (D : Dat.{u} M t₁) : meanL D.sys.P ((∏ j, V M t₁ (d j)) D) = 0 := by
  have h1 := sep (Nat.succ_pos n) d h
  refine tr_zero (s := {k | ‖k - toC (∑ j, Dvec (d j))‖ < 0.011 + 0.0115 * n}) (measurableSet_lt (by fun_prop) measurable_const) (con_lev (prod_rp d D)) ?_
  rw [Set.mem_setOf_eq, zero_sub, norm_neg, not_lt]
  refine le_trans ?_ h1
  interval_cases n <;> norm_num

lemma pow3_sum {R : Type*} [CommRing R] (a : Fin 24 → R) : (∑ j, a j) ^ 3 = ∑ i, ∑ j, ∑ k, a i * a j * a k := by
  rw [pow_succ, sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
lemma pow4_sum {R : Type*} [CommRing R] (a : Fin 24 → R) : (∑ j, a j) ^ 4 = ∑ i, ∑ j, ∑ k, ∑ l, a i * a j * a k * a l := by
  rw [pow_succ, pow3_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
lemma val_sum {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] {I : Type*} (s : Finset I) (f : I → smAlg Ω) (ω : Ω) : (∑ i ∈ s, f i).1 ω = ∑ i ∈ s, (f i).1 ω := by
  rw [show ((∑ i ∈ s, f i : smAlg Ω)).1 = ∑ i ∈ s, (f i).1 from map_sum (smAlg Ω).val f s, Finset.sum_apply]
lemma val_mul {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (f g : smAlg Ω) (ω : Ω) : (f * g).1 ω = f.1 ω * g.1 ω := rfl
lemma val_ite {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (c : Prop) [Decidable c] (f : smAlg Ω) (ω : Ω) : (if c then f else 0).1 ω = if c then f.1 ω else 0 := by
  split_ifs <;> rfl
lemma meanL_val {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (f : smAlg Ω) : meanL P f = ∫ ω, f.1 ω ∂P := rfl

/-- the part of the field near the star: `u = t ∑ a_d e^{i d·x}` -/
noncomputable def us (D : Dat.{u} M t₁) : smAlg D.sys.Ω := (D.t : ℂ) • ∑ j, V M t₁ j D
lemma us_cj (D : Dat.{u} M t₁) : cj D.us = D.us := by
  rw [us, cj_smul, conj_ofReal]
  congr 1
  have h1 : cj (∑ j, V M t₁ j D) = ∑ j, cj (V M t₁ j D) := by
    refine Subtype.ext (funext fun ω => ?_)
    change (starRingEnd ℂ) ((∑ j, V M t₁ j D).1 ω) = _
    rw [val_sum, val_sum, map_sum]; rfl
  rw [h1]; simp only [V_cj]
  exact (Function.Involutive.bijective (f := negI) negI_negI).sum_comp fun j => V M t₁ j D

/-- the part `u` as a real field -/
noncomputable def ur (D : Dat.{u} M t₁) : D.sys.Ω → ℝ := reS D.us
lemma ur_eq (D : Dat.{u} M t₁) (ω : D.sys.Ω) : D.us.1 ω = (D.ur ω : ℂ) := reS_eq D.us_cj ω

lemma triple (i j k : Fin 24) (D : Dat.{u} M t₁) (h : Dvec i + Dvec j + Dvec k ≠ 0) : meanL D.sys.P (V M t₁ i D * V M t₁ j D * V M t₁ k D) = 0 := by
  have := mean_zero (n := 2) (by norm_num) ![i, j, k] (by simpa [Fin.sum_univ_three] using h) D
  rwa [Fin.prod_univ_three] at this
lemma quad (i j k l : Fin 24) (D : Dat.{u} M t₁) (h : Dvec i + Dvec j + Dvec k + Dvec l ≠ 0) :
    meanL D.sys.P (V M t₁ i D * V M t₁ j D * V M t₁ k D * V M t₁ l D) = 0 := by
  have := mean_zero (n := 3) (by norm_num) ![i, j, k, l] (by simpa [Fin.sum_univ_four] using h) D
  rwa [Fin.prod_univ_four] at this
lemma pair (i j : Fin 24) (D : Dat.{u} M t₁) (h : Dvec i + Dvec j ≠ 0) : meanL D.sys.P (V M t₁ i D * V M t₁ j D) = 0 := by
  have := mean_zero (n := 1) (by norm_num) ![i, j] (by simpa [Fin.sum_univ_two] using h) D
  rwa [Fin.prod_univ_two] at this

lemma mean2 (D : Dat.{u} M t₁) : meanL D.sys.P ((∑ j, V M t₁ j D) ^ 2) = ∫ ω, m2 (D.pt ω) ∂D.sys.P := by
  have h1 : (∑ j, V M t₁ j D) ^ 2 = ∑ i, ∑ j, V M t₁ i D * V M t₁ j D := by rw [sq, Finset.sum_mul_sum]
  have h2 : meanL D.sys.P (∑ i, ∑ j, V M t₁ i D * V M t₁ j D) = meanL D.sys.P (∑ i, V M t₁ (negI i) D * V M t₁ i D) := by
    rw [Finset.sum_comm]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_eq_single (negI j) (fun i _ hi => pair i j D fun h => hi (Dvec_injective ?_)) fun h => absurd (Finset.mem_univ _) h
    rw [Dvec_negI]; exact eq_neg_of_add_eq_zero_left h
  rw [h1, h2, meanL_val]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [val_sum, val_mul, m2, pt]

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (v : Fin 24 → smAlg Ω)
lemma meanL_if (c : Prop) [Decidable c] (f : smAlg Ω) (h : ¬c → meanL P f = 0) : meanL P f = meanL P (if c then f else 0) := by
  split_ifs with hc
  · rfl
  · rw [h hc, map_zero]
lemma meanL_of (f : smAlg Ω) (g : Ω → ℂ) (h : ∀ ω, f.1 ω = g ω) : meanL P f = ∫ ω, g ω ∂P := integral_congr_ae (Eventually.of_forall h)
lemma val3 (ω : Ω) : (∑ i, ∑ j, ∑ k, if Dvec i + Dvec j + Dvec k = 0 then v i * v j * v k else 0 : smAlg Ω).1 ω = m3 (fun j => (v j).1 ω) := by
  rw [val_sum, m3]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [val_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [val_ite]; rfl
lemma gen3 (h : ∀ i j k, Dvec i + Dvec j + Dvec k ≠ 0 → meanL P (v i * v j * v k) = 0) : meanL P ((∑ j, v j) ^ 3) = ∫ ω, m3 (fun j => (v j).1 ω) ∂P := by
  have h2 : meanL P (∑ i, ∑ j, ∑ k, v i * v j * v k) = meanL P (∑ i, ∑ j, ∑ k, if Dvec i + Dvec j + Dvec k = 0 then v i * v j * v k else 0) := by
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun k _ => meanL_if P _ _ (h i j k)
  rw [pow3_sum, h2]; exact meanL_of P _ _ (val3 v)
lemma val4 (ω : Ω) : (∑ i, ∑ j, ∑ k, ∑ l, if Dvec i + Dvec j + Dvec k + Dvec l = 0 then v i * v j * v k * v l else 0 : smAlg Ω).1 ω = m4 (fun j => (v j).1 ω) := by
  rw [val_sum, m4]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [val_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [val_sum]; refine Finset.sum_congr rfl fun l _ => ?_
  rw [val_ite]; rfl
lemma mid4 (h : ∀ i j k l, Dvec i + Dvec j + Dvec k + Dvec l ≠ 0 → meanL P (v i * v j * v k * v l) = 0) :
    meanL P (∑ i, ∑ j, ∑ k, ∑ l, v i * v j * v k * v l) = meanL P (∑ i, ∑ j, ∑ k, ∑ l, if Dvec i + Dvec j + Dvec k + Dvec l = 0 then v i * v j * v k * v l else 0) := by
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun l _ => meanL_if P _ _ (h i j k l)
lemma gen4 (h : ∀ i j k l, Dvec i + Dvec j + Dvec k + Dvec l ≠ 0 → meanL P (v i * v j * v k * v l) = 0) : meanL P ((∑ j, v j) ^ 4) = ∫ ω, m4 (fun j => (v j).1 ω) ∂P := by
  have e : (∑ j, v j) ^ 4 = ∑ i, ∑ j, ∑ k, ∑ l, v i * v j * v k * v l := pow4_sum v
  exact (congrArg (meanL P) e).trans ((mid4 P v h).trans (meanL_of P _ _ (val4 v)))
end

lemma mean3 (D : Dat.{u} M t₁) : meanL D.sys.P ((∑ j, V M t₁ j D) ^ 3) = ∫ ω, m3 (D.pt ω) ∂D.sys.P :=
  gen3 D.sys.P (fun j => V M t₁ j D) fun i j k h => triple i j k D h
lemma mean4 (D : Dat.{u} M t₁) : meanL D.sys.P ((∑ j, V M t₁ j D) ^ 4) = ∫ ω, m4 (D.pt ω) ∂D.sys.P :=
  gen4 D.sys.P (fun j => V M t₁ j D) fun i j k l h => quad i j k l D h
end Dat
end Dodecagonal
