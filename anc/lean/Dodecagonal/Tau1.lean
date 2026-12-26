import Dodecagonal.Sheet7
import Dodecagonal.ErgodicField
import Dodecagonal.Bernstein
import Dodecagonal.Fibre
import Dodecagonal.Split

/-! # The eight sheets of a field with spectrum on the two circles -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ContDiff
open Rep

/-- the sheets: the lengths of the two wave vectors, and the orientation -/
abbrev SJ : Type := (Bool × Bool) × Bool
/-- the orientation as a sign -/
def sgn (b : Bool) : ℝ := if b then 1 else -1
/-- the pair of wave vectors on the sheet `j` with sum `s` -/
noncomputable def pJ (j : SJ) (s : ℂ) : ℂ × ℂ := ps (rad j.1.1) (rad j.1.2) (sgn j.2) s
lemma pJ_meas (j : SJ) : Measurable (pJ j) := ps_meas _ _ _
lemma pJ_sum (j : SJ) (s : ℂ) : (pJ j s).1 + (pJ j s).2 = s := kk_add_ll _ _ _ _

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable [ErgodicVAdd ℂ Ω P] {f : Lp ℂ 4 P} {g : Bool → Lp ℂ 4 P}

/-- the spectral measure of each part is at most the spectral measure of the field -/
lemma KField.spec_le (h : KField P f g) (i : Bool) : (R2 P).spec (incl P (g i)) ≤ specF f := by
  have hm : ∀ j : Bool, MeasurableSet {k : ℂ | ‖k‖ = rad j} := fun j => measurableSet_eq_fun measurable_norm measurable_const
  have h1 : ∀ i j : Bool, (R2 P).sp (incl P (g i)) (ind {k : ℂ | ‖k‖ = rad j}) = if i = j then incl P (g i) else 0 := by
    intro i j
    have h2 := helm_spec (rad_pos i).le (helm_incl (h.helm i))
    split_ifs with hij
    · subst hij; exact ind_of_ae_mem (hm i) h2
    · have : (R2 P).sp (incl P (g i)) (ind {k : ℂ | ‖k‖ = rad j}) = (R2 P).sp (incl P (g i)) fun _ => 0 * 1 := by
        refine (R2 P).sp_congr ((ind_bmu (hm j)).memLp _) ?_
        filter_upwards [h2] with k hk
        have h3 : k ∉ {k : ℂ | ‖k‖ = rad j} := by
          intro h4
          have h5 : rad i = rad j := hk.symm.trans h4
          cases i <;> cases j <;> simp [rad] at h5 hij
          · exact q_ne_one h5.symm
          · exact q_ne_one h5
        simp [ind, h3]
      rw [this, sp_msmul (Bmu.const 1), zero_smul]
  have h2 : incl P (g i) = (R2 P).sp (incl P f) (ind {k : ℂ | ‖k‖ = rad i}) := by
    conv_rhs => rw [h.sum, map_sum, sp_vfsum _ (ind_bmu (hm i))]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h2, (R2 P).spec_sp ((ind_bmu (hm i)).memLp _)]
  refine Measure.le_iff.2 fun B hB => ?_
  rw [withDensity_apply _ hB]
  calc _ ≤ ∫⁻ _ in B, 1 ∂((R2 P).spec (incl P f)) := by
        refine lintegral_mono fun k => ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (norm_nonneg _) (ind_norm_le _ k))
    _ = specF f B := by rw [lintegral_one, Measure.restrict_apply_univ]; rfl

/-- **Decomposition into sheets**, equation (3.7) of the paper. -/
theorem exists_vJ (h : KField P f g) : ∃ v : SJ → Lp ℂ 2 P,
    (∀ y z, (R2 P).sp (mul4 P ((R4 P).U y f) ((R4 P).U z f)) (ind {0}ᶜ) = ∑ j, (R2 P).sp (v j) fun s => gx LC (y, z) (pJ j s)) ∧
    (∀ j, (R2 P).sp (v j) (ind {0}ᶜ) = v j) ∧
    (∀ j, ((R2 P).spec (v j)).map (pJ j) ≤ (specF f).prod (specF f)) := by
  have key : ∀ ij : Bool × Bool, ∃ w : Bool → Lp ℂ 2 P, Shp (rad ij.1) (rad ij.2) (g ij.1) (g ij.2) {0}ᶜ (w true) (w false) ∧ ∀ e, (R2 P).sp (w e) (ind {0}ᶜ) = w e := by
    intro ij
    obtain ⟨w₁, w₂, h1, h2, h3⟩ := exists_sheets (rad_pos ij.1) (rad_pos ij.2) (h.helm ij.1) (h.helm ij.2)
    exact ⟨fun e => if e then w₁ else w₂, by simpa using h1, fun e => by cases e <;> simpa⟩
  choose w hw h0 using key
  have m0 : MeasurableSet ({0}ᶜ : Set ℂ) := (measurableSet_singleton (0 : ℂ)).compl
  refine ⟨fun j => w j.1 j.2, fun y z => ?_, fun j => h0 j.1 j.2, fun j => ?_⟩
  · have e1 : mul4 P ((R4 P).U y f) ((R4 P).U z f) = ∑ ij : Bool × Bool, mul4 P ((R4 P).U y (g ij.1)) ((R4 P).U z (g ij.2)) := by
      conv_lhs => rw [h.sum]
      rw [map_sum, map_sum, map_sum, Fintype.sum_prod_type]
      simp only [_root_.sum_apply, map_sum]
      exact Finset.sum_comm
    rw [e1, sp_vfsum _ (ind_bmu m0), Fintype.sum_prod_type (f := fun j : SJ => (R2 P).sp (w j.1 j.2) fun s => gx LC (y, z) (pJ j s))]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [(hw ij).law, Fintype.sum_bool]
    simp only [pJ, sgn, if_true, Bool.false_eq_true, if_false, ← eS_gx]
  · have h1 := lift_le m0 (hw j.1)
    have h2 : ((R2 P).spec (w j.1 j.2)).map (pJ j) ≤ ((R2 P).spec (incl P (g j.1.1))).prod ((R2 P).spec (incl P (g j.1.2))) := by
      obtain ⟨ij, e⟩ := j
      cases e
      · exact (Measure.le_add_left le_rfl).trans h1
      · exact (Measure.le_add_right le_rfl).trans h1
    exact h2.trans (Measure.prod_mono (h.spec_le _) (h.spec_le _))
end
end Dodecagonal
