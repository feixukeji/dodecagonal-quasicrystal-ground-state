import Dodecagonal.Tau1

/-! # The fourth moment as an integral over quadruples of wave vectors -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace
open Rep

/-- quadruples of wave vectors -/
abbrev W4 : Type := Fin 4 → ℂ
/-- the quadruple `(k, -k, l, -l)` -/
def qZ (p : ℂ × ℂ) : W4 := ![p.1, -p.1, p.2, -p.2]
/-- the quadruple of two sheets over `s` -/
noncomputable def qJ (i j : SJ) (s : ℂ) : W4 := ![-(pJ i s).1, -(pJ i s).2, (pJ j s).1, (pJ j s).2]
lemma qZ_meas : Measurable qZ := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i
  · exact measurable_fst
  · exact measurable_fst.neg
  · exact measurable_snd
  · exact measurable_snd.neg
lemma qJ_meas (i j : SJ) : Measurable (qJ i j) := by
  refine measurable_pi_iff.2 fun l => ?_
  have h1 := (pJ_meas i).fst
  have h2 := (pJ_meas i).snd
  have h3 := (pJ_meas j).fst
  have h4 := (pJ_meas j).snd
  fin_cases l
  · exact h1.neg
  · exact h2.neg
  · exact h3
  · exact h4

noncomputable def L4 : W4 →ₗ[ℝ] W4 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => ∑ i, ⟪p i, q i⟫_ℝ)
    (fun p p' q => by simp only [Pi.add_apply, inner_add_left, Finset.sum_add_distrib])
    (fun r p q => by simp only [Pi.smul_apply, real_inner_smul_left, smul_eq_mul, Finset.mul_sum])
    (fun p q q' => by simp only [Pi.add_apply, inner_add_right, Finset.sum_add_distrib])
    (fun r p q => by simp only [Pi.smul_apply, real_inner_smul_right, smul_eq_mul, Finset.mul_sum])
lemma L4_apply (p q : W4) : L4 p q = ∑ i, ⟪p i, q i⟫_ℝ := rfl
lemma L4_nform : NForm L4 := by
  refine ⟨?_, fun v hv h => hv ?_⟩
  · simp only [L4_apply]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).inner ((continuous_apply i).comp continuous_snd)
  · have h1 := LinearMap.congr_fun h v
    rw [L4_apply, LinearMap.zero_apply] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => real_inner_self_nonneg (x := v i)).1 h1
    funext i
    exact inner_self_eq_zero.1 (h2 i (Finset.mem_univ i))

/-- bounded measurable functions of the quadruple -/
structure BmW (w : W4 → ℂ) : Prop where
  meas : Measurable w
  bdd : ∃ C : ℝ, ∀ x, ‖w x‖ ≤ C
lemma gx4_bm (y : W4) : BmW (gx L4 y) := ⟨(gx_cont L4_nform y).measurable, 1, fun x => (gx_norm y x).le⟩

lemma gx4_qZ (y : W4) (p : ℂ × ℂ) : gx L4 y (qZ p) = ex (y 0 - y 1) p.1 * ex (y 2 - y 3) p.2 := by
  rw [gx, L4_apply, Fin.sum_univ_four, ex, ex, ← Complex.exp_add]
  congr 1
  simp only [qZ, Matrix.cons_val, inner_neg_left, inner_sub_right]
  push_cast; ring
lemma gx4_qJ (y : W4) (i j : SJ) (s : ℂ) : gx L4 y (qJ i j s) = (starRingEnd ℂ) (gx LC (y 0, y 1) (pJ i s)) * gx LC (y 2, y 3) (pJ j s) := by
  rw [← gx_neg, gx, gx, gx, L4_apply, Fin.sum_univ_four, LC_apply, LC_apply, ← Complex.exp_add]
  congr 1
  simp only [qJ, Matrix.cons_val, inner_neg_left, inner_neg_right, Prod.fst_neg, Prod.snd_neg]
  push_cast; ring

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable [ErgodicVAdd ℂ Ω P] {f : Lp ℂ 4 P} {g : Bool → Lp ℂ 4 P}

/-- The decomposition of the products of a field into sheets, together with the densities of the correlations of the
sheets. `G` is a set of pairs of wave vectors of full measure. -/
structure SheetDec (f : Lp ℂ 4 P) (G : Set (ℂ × ℂ)) where
  v : SJ → Lp ℂ 2 P
  D : SJ → SJ → ℂ → ℂ
  law : ∀ y z, (R2 P).sp (mul4 P ((R4 P).U y f) ((R4 P).U z f)) (ind {0}ᶜ) = ∑ j, (R2 P).sp (v j) fun s => gx LC (y, z) (pJ j s)
  nz : ∀ j, (R2 P).sp (v j) (ind {0}ᶜ) = v j
  le : ∀ j, ((R2 P).spec (v j)).map (pJ j) ≤ (specF f).prod (specF f)
  int : ∀ i j, Integrable (D i j) ((R2 P).spec (v j))
  corr : ∀ i j m, Bmu m → ⟪v i, (R2 P).sp (v j) m⟫_ℂ = ∫ s, m s * D i j s ∂((R2 P).spec (v j))
  supp : ∀ i j s, D i j s ≠ 0 → s ≠ 0 ∧ pJ i s ∈ G ∧ pJ j s ∈ G

theorem exists_sheetDec (h : KField P f g) {G : Set (ℂ × ℂ)} (hG : MeasurableSet G) (h0 : ((specF f).prod (specF f)) Gᶜ = 0) : Nonempty (SheetDec f G) := by
  obtain ⟨v, h1, h2, h3⟩ := exists_vJ h
  have m0 : MeasurableSet ({0}ᶜ : Set ℂ) := (measurableSet_singleton (0 : ℂ)).compl
  set A : SJ → Set ℂ := fun j => {0}ᶜ ∩ pJ j ⁻¹' G with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j => m0.inter (pJ_meas j hG)
  have hv : ∀ j, (R2 P).sp (v j) (ind (A j)) = v j := by
    intro j
    refine ind_of_ae_mem (hAm j) ?_
    have h4 : ((R2 P).spec (v j)) (pJ j ⁻¹' Gᶜ) = 0 := by
      rw [← Measure.map_apply (pJ_meas j) hG.compl]
      exact le_antisymm ((h3 j Gᶜ).trans h0.le) zero_le
    have h5 : ∀ᵐ s ∂((R2 P).spec (v j)), s ∈ pJ j ⁻¹' G := by
      rw [ae_iff]; exact h4
    filter_upwards [ae_mem_of_ind m0 (h2 j), h5] with s a b
    exact ⟨a, b⟩
  have key : ∀ i j, ∃ D : ℂ → ℂ, Integrable D ((R2 P).spec (v j)) ∧ (∀ m, Bmu m → ⟪v i, (R2 P).sp (v j) m⟫_ℂ = ∫ s, m s * D s ∂((R2 P).spec (v j))) ∧ ∀ s, D s ≠ 0 → s ∈ A i ∧ s ∈ A j := by
    intro i j
    obtain ⟨D, hD, hD2⟩ := exists_cross (R2 P) (v i) (v j)
    have b := (ind_bmu (hAm i)).mul (ind_bmu (hAm j))
    have hD1 : Integrable D ((R2 P).spec (v j)) := MemLp.integrable (q := 2) one_le_two hD
    refine ⟨fun s => ind (A i) s * ind (A j) s * D s, ?_, fun m hm => ?_, fun s hs => ?_⟩
    · obtain ⟨b1, C, hC⟩ := b
      exact hD1.bdd_mul (c := C) b1.aestronglyMeasurable (Eventually.of_forall hC)
    · have e1 : ⟪v i, (R2 P).sp (v j) m⟫_ℂ = ⟪v i, (R2 P).sp (v j) fun s => (ind (A i) s * ind (A j) s) * m s⟫_ℂ := by
        have e2 : (R2 P).sp (v j) (fun s => (ind (A i) s * ind (A j) s) * m s) = (R2 P).sp (v j) fun s => (starRingEnd ℂ) (ind (A i) s) * (m s * ind (A j) s) := by
          congr 1; funext s
          have : (starRingEnd ℂ) (ind (A i) s) = ind (A i) s := by unfold ind; by_cases h : s ∈ A i <;> simp [h]
          rw [this]; ring
        rw [e2, ← (R2 P).inner_sp_sp (ind_bmu (hAm i)) (hm.mul (ind_bmu (hAm j))), hv i, ← sp_mmul (ind_bmu (hAm j)) hm, hv j]
      rw [e1, hD2 _ ((b.mul hm).memLp _)]
      exact integral_congr_ae (Eventually.of_forall fun s => by ring)
    · have h4 := left_ne_zero_of_mul hs
      exact ⟨ind_ne (left_ne_zero_of_mul h4), ind_ne (right_ne_zero_of_mul h4)⟩
  choose D hD using key
  exact ⟨⟨v, D, h1, h2, h3, fun i j => (hD i j).1, fun i j => (hD i j).2.1, fun i j s hs => ⟨((hD i j).2.2 s hs).1.1, ((hD i j).2.2 s hs).1.2, ((hD i j).2.2 s hs).2.2⟩⟩⟩

variable {G : Set (ℂ × ℂ)}
/-- the integral of `w` with respect to the measure `τ` of Lemma 3.1 -/
noncomputable def Quad (S : SheetDec f G) (w : W4 → ℂ) : ℂ :=
  ∫ p, w (qZ p) ∂((specF f).prod (specF f)) + ∑ i, ∑ j, ∫ s, w (qJ i j s) * S.D i j s ∂((R2 P).spec (S.v j))

lemma sp_ind_zero (X : Lp ℂ 2 P) : (R2 P).sp X (ind {0}) = Lp.const 2 P (∫ ω, X ω ∂P) := by
  have h1 := (atom_zero_sp (R := R2 P) (f := X) (m := fun _ => 1) (memLp_const 1)).2
  rw [(R2 P).sp_one, atom_zero] at h1
  rw [h1]; congr 1; funext k
  by_cases h : k = 0
  · subst h; simp [ind, ind0_zero]
  · simp [ind, h, ind0_ne h]

lemma mean_mulU (hr : star f = f) (y z : ℂ) : ∫ ω, mul4 P ((R4 P).U y f) ((R4 P).U z f) ω ∂P = ∫ k, ex (z - y) k ∂(specF f) := by
  have h1 : (R4 P).U y f = star ((R4 P).U y f) := by rw [← R4_star, hr]
  conv_lhs => rw [h1]
  rw [integral_star_mul, corr_incl, charFun_apply]; rfl

/-- **Lemma 3.1 (a)** for exponentials -/
theorem Quad_gx (hr : star f = f) (S : SheetDec f G) (y : W4) :
    Quad S (gx L4 y) = ⟪mul4 P ((R4 P).U (y 0) f) ((R4 P).U (y 1) f), mul4 P ((R4 P).U (y 2) f) ((R4 P).U (y 3) f)⟫_ℂ := by
  set X := mul4 P ((R4 P).U (y 0) f) ((R4 P).U (y 1) f) with hX
  set Y := mul4 P ((R4 P).U (y 2) f) ((R4 P).U (y 3) f) with hY
  have m0 : MeasurableSet ({0} : Set ℂ) := measurableSet_singleton (0 : ℂ)
  have hsw : Y = mul4 P ((R4 P).U (y 3) f) ((R4 P).U (y 2) f) := by
    apply Lp.ext
    filter_upwards [mul4_coe ((R4 P).U (y 2) f) ((R4 P).U (y 3) f), mul4_coe ((R4 P).U (y 3) f) ((R4 P).U (y 2) f)] with ω h1 h2
    rw [hY, h1, h2, mul_comm]
  have e1 : (R2 P).sp Y (ind {0}) + (R2 P).sp Y (ind {0}ᶜ) = Y := by
    rw [← sp_madd (ind_bmu m0) (ind_bmu m0.compl)]
    conv_rhs => rw [← (R2 P).sp_one (f := Y)]
    congr 1; funext k
    by_cases h : k = 0 <;> simp [ind, h]
  have e2 : ⟪X, (R2 P).sp Y (ind {0}ᶜ)⟫_ℂ = ⟪(R2 P).sp X (ind {0}ᶜ), (R2 P).sp Y (ind {0}ᶜ)⟫_ℂ := by
    rw [(R2 P).inner_sp_sp (ind_bmu m0.compl) (ind_bmu m0.compl)]
    congr 2; funext k
    by_cases h : k = 0 <;> simp [ind, h]
  conv_rhs => rw [← e1, inner_add_right, e2, sp_ind_zero, inner_const, S.law, S.law]
  rw [Quad]
  congr 1
  · have h1 : (starRingEnd ℂ) (∫ ω, X ω ∂P) = ∫ k, ex (y 0 - y 1) k ∂(specF f) := by
      rw [hX, mean_mulU hr, conj_int]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only
      rw [ex, ex, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, inner_sub_right, inner_sub_right]
      congr 1; push_cast; ring
    have h2 : ∫ ω, Y ω ∂P = ∫ k, ex (y 2 - y 3) k ∂(specF f) := by rw [hsw, mean_mulU hr]
    have h3 : ∫ p, gx L4 y (qZ p) ∂((specF f).prod (specF f)) = (∫ k, ex (y 0 - y 1) k ∂(specF f)) * ∫ k, ex (y 2 - y 3) k ∂(specF f) := by
      simp only [gx4_qZ]; exact integral_prod_mul _ _
    rw [h1, h2, h3]
  · have b1 : ∀ (y z : ℂ) (j : SJ), Bmu fun s => gx LC (y, z) (pJ j s) := fun y z j =>
      ⟨(gx_cont LC_nform (y, z)).measurable.comp (pJ_meas j), 1, fun s => (gx_norm _ _).le⟩
    have e3 : ∀ i j, ∫ s, gx L4 y (qJ i j s) * S.D i j s ∂((R2 P).spec (S.v j)) = ⟪(R2 P).sp (S.v i) (fun s => gx LC (y 0, y 1) (pJ i s)), (R2 P).sp (S.v j) (fun s => gx LC (y 2, y 3) (pJ j s))⟫_ℂ := by
      intro i j
      simp only [gx4_qJ]
      rw [(R2 P).inner_sp_sp (b1 _ _ i) (b1 _ _ j)]
      exact (S.corr i j _ ((b1 _ _ i).conj.mul (b1 _ _ j))).symm
    simp only [e3, sum_inner, inner_sum]
    exact Finset.sum_comm
end
end Dodecagonal
