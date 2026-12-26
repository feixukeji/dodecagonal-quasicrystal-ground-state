import Dodecagonal.Tau2

/-! # The measure `τ`: representation by a density, uniqueness, invariance under permutations -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace
open Rep

lemma BmW.int {w : W4 → ℂ} (hw : BmW w) {m : Measure W4} {H : W4 → ℂ} (h : Integrable H m) : Integrable (fun x => w x * H x) m := by
  obtain ⟨h1, C, hC⟩ := hw
  exact h.bdd_mul (c := C) h1.aestronglyMeasurable (Eventually.of_forall hC)
lemma BmW.add {w w' : W4 → ℂ} (h : BmW w) (h' : BmW w') : BmW fun x => w x + w' x := by
  obtain ⟨h1, C, hC⟩ := h
  obtain ⟨h2, C', hC'⟩ := h'
  exact ⟨h1.add h2, C + C', fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩
lemma BmW.mul {w w' : W4 → ℂ} (h : BmW w) (h' : BmW w') : BmW fun x => w x * w' x := by
  obtain ⟨h1, C, hC⟩ := h
  obtain ⟨h2, C', hC'⟩ := h'
  exact ⟨h1.mul h2, C * C', fun x => by rw [norm_mul]; exact mul_le_mul (hC x) (hC' x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))⟩
lemma BmW.const (c : ℂ) : BmW fun _ => c := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩
lemma BmW.comp {w : W4 → ℂ} (h : BmW w) {T : W4 → W4} (hT : Measurable T) : BmW fun x => w (T x) := by
  obtain ⟨h1, C, hC⟩ := h
  exact ⟨h1.comp hT, C, fun x => hC _⟩

/-- finitely many complex measures given by densities have a common representation -/
lemma combine_meas {ι : Type*} [Fintype ι] (m : ι → Measure W4) [hf : ∀ i, IsFiniteMeasure (m i)] {H : ι → W4 → ℂ} (h : ∀ i, Integrable (H i) (m i)) :
    ∃ (M : Measure W4) (K : W4 → ℂ), IsFiniteMeasure M ∧ Integrable K M ∧ ∀ w, BmW w → ∫ x, w x * K x ∂M = ∑ i, ∫ x, w x * H i x ∂(m i) := by
  classical
  set M : Measure W4 := ∑ i, m i with hM
  have hMf : IsFiniteMeasure M := by rw [hM]; infer_instance
  have hac : ∀ i, m i ≪ M := fun i s hs => by
    rw [hM, Measure.finsetSum_apply] at hs
    exact (Finset.sum_eq_zero_iff.1 hs) i (Finset.mem_univ i)
  haveI hL : ∀ i, (m i).HaveLebesgueDecomposition M := fun i => Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hi : ∀ i, Integrable (fun x => ((m i).rnDeriv M x).toReal • H i x) M := fun i => (integrable_rnDeriv_smul_iff (hac i)).2 (h i)
  refine ⟨M, fun x => ∑ i, ((m i).rnDeriv M x).toReal • H i x, hMf, integrable_finsetSum _ fun i _ => hi i, fun w hw => ?_⟩
  have e1 : ∀ i, ∫ x, w x * H i x ∂(m i) = ∫ x, w x * (((m i).rnDeriv M x).toReal • H i x) ∂M := by
    intro i
    rw [← integral_rnDeriv_smul (hac i)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.real_smul]; ring
  simp only [e1, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => hw.int (hi i)

/-- a complex measure is determined by its Fourier transform -/
lemma cm_uniq {m₁ m₂ : Measure W4} [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] {H₁ H₂ : W4 → ℂ} (h1 : Integrable H₁ m₁) (h2 : Integrable H₂ m₂)
    (h : ∀ y, ∫ x, gx L4 y x * H₁ x ∂m₁ = ∫ x, gx L4 y x * H₂ x ∂m₂) {w : W4 → ℂ} (hw : BmW w) : ∫ x, w x * H₁ x ∂m₁ = ∫ x, w x * H₂ x ∂m₂ := by
  let m : Bool → Measure W4 := fun b => if b then m₁ else m₂
  have hf : ∀ i, IsFiniteMeasure (m i) := fun i => by cases i <;> simpa [m]
  obtain ⟨M, K, hM, hK, hs⟩ := combine_meas m (H := fun b => if b then H₁ else fun x => -H₂ x) (fun i => by
    cases i
    · simpa [m] using h2.neg
    · simpa [m] using h1)
  have hs' : ∀ w, BmW w → ∫ x, w x * K x ∂M = ∫ x, w x * H₁ x ∂m₁ - ∫ x, w x * H₂ x ∂m₂ := by
    intro w hw
    rw [hs w hw, Fintype.sum_bool]
    simp only [m, if_true, Bool.false_eq_true, if_false, mul_neg, integral_neg]; ring
  have h0 : K =ᵐ[M] 0 := complex_zero' L4_nform hK fun y => by rw [hs' _ (gx4_bm y), h y, sub_self]
  have h3 := hs' w hw
  rw [integral_congr_ae (g := fun _ => 0) (by filter_upwards [h0] with x hx; rw [hx, Pi.zero_apply, mul_zero]), integral_zero] at h3
  exact (sub_eq_zero.1 h3.symm)

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable [ErgodicVAdd ℂ Ω P] {f : Lp ℂ 4 P} {g : Bool → Lp ℂ 4 P} {G : Set (ℂ × ℂ)}

/-- the functional `Quad` is the integral against a complex measure -/
theorem exists_tau (S : SheetDec f G) : ∃ (M : Measure W4) (K : W4 → ℂ), IsFiniteMeasure M ∧ Integrable K M ∧ ∀ w, BmW w → ∫ x, w x * K x ∂M = Quad S w := by
  classical
  set D' : SJ → SJ → ℂ → ℂ := fun i j => (S.int i j).1.mk (S.D i j) with hD'
  have hDm : ∀ i j, Measurable (D' i j) := fun i j => (S.int i j).1.stronglyMeasurable_mk.measurable
  have hDe : ∀ i j, S.D i j =ᵐ[(R2 P).spec (S.v j)] D' i j := fun i j => (S.int i j).1.ae_eq_mk
  let m : Option (SJ × SJ) → Measure W4 := fun o => match o with
    | none => ((specF f).prod (specF f)).map qZ
    | some ij => ((R2 P).spec (S.v ij.2)).map (qJ ij.1 ij.2)
  let H : Option (SJ × SJ) → W4 → ℂ := fun o => match o with
    | none => fun _ => 1
    | some ij => fun x => D' ij.1 ij.2 (x 2 + x 3)
  have hf : ∀ i, IsFiniteMeasure (m i) := fun i => by
    cases i
    · exact Measure.isFiniteMeasure_map _ _
    · exact Measure.isFiniteMeasure_map _ _
  have hs : Measurable fun x : W4 => x 2 + x 3 := (measurable_pi_apply 2).add (measurable_pi_apply 3)
  have hq : ∀ i j s, qJ i j s 2 + qJ i j s 3 = s := fun i j s => pJ_sum j s
  have hi : ∀ i, Integrable (H i) (m i) := by
    rintro (_ | ⟨i, j⟩)
    · exact integrable_const _
    · refine (integrable_map_measure ((hDm i j).comp hs).aestronglyMeasurable (qJ_meas i j).aemeasurable).2 ?_
      refine ((S.int i j).congr (hDe i j)).congr (Eventually.of_forall fun s => ?_)
      simp only [H, Function.comp, hq]
  obtain ⟨M, K, h1, h2, h3⟩ := combine_meas m hi
  refine ⟨M, K, h1, h2, fun w hw => ?_⟩
  rw [h3 w hw, Fintype.sum_option, Quad, Fintype.sum_prod_type]
  congr 1
  · simp only [m, H, mul_one]
    exact integral_map qZ_meas.aemeasurable hw.meas.aestronglyMeasurable
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [m, H]
    refine (integral_map (f := fun x : W4 => w x * D' i j (x 2 + x 3)) (qJ_meas i j).aemeasurable (hw.meas.mul ((hDm i j).comp hs)).aestronglyMeasurable).trans ?_
    refine integral_congr_ae ?_
    filter_upwards [hDe i j] with s h4
    simp only [hq, h4]

/-- **Lemma 3.1 (a)** for exponentials, in symmetric form -/
theorem Quad_prod (hr : star f = f) (S : SheetDec f G) (y : W4) : Quad S (gx L4 y) = ∫ ω, ∏ i, (R4 P).U (y i) f ω ∂P := by
  rw [Quad_gx hr, inner2]
  refine integral_congr_ae ?_
  have hs : ∀ y : ℂ, ∀ᵐ ω ∂P, (starRingEnd ℂ) ((R4 P).U y f ω) = (R4 P).U y f ω := by
    intro y
    have h1 : star ((R4 P).U y f) = (R4 P).U y f := by rw [← R4_star, hr]
    filter_upwards [star_coe ((R4 P).U y f)] with ω h2
    rw [← h2, h1]
  filter_upwards [mul4_coe ((R4 P).U (y 0) f) ((R4 P).U (y 1) f), mul4_coe ((R4 P).U (y 2) f) ((R4 P).U (y 3) f), hs (y 0), hs (y 1)] with ω h1 h2 h3 h4
  rw [h1, h2, map_mul, h3, h4, Fin.prod_univ_four]; ring

lemma perm_meas (π : Equiv.Perm (Fin 4)) : Measurable fun x : W4 => fun i => x (π i) := measurable_pi_iff.2 fun i => measurable_pi_apply _

/-- **invariance under permutations** -/
theorem Quad_perm (hr : star f = f) (S : SheetDec f G) (π : Equiv.Perm (Fin 4)) {w : W4 → ℂ} (hw : BmW w) : Quad S (fun x => w fun i => x (π i)) = Quad S w := by
  obtain ⟨M, K, h1, h2, h3⟩ := exists_tau S
  have hT := perm_meas π
  have hT' := perm_meas π.symm
  have hKm := h2.1.stronglyMeasurable_mk.measurable
  have hKe := h2.1.ae_eq_mk
  set K' := h2.1.mk K with hK'
  set M' := M.map fun x : W4 => fun i => x (π i) with hM'
  have hM'f : IsFiniteMeasure M' := Measure.isFiniteMeasure_map _ _
  have e1 : ∀ w : W4 → ℂ, BmW w → ∫ x, w x * K' (fun i => x (π.symm i)) ∂M' = ∫ x, w (fun i => x (π i)) * K x ∂M := by
    intro w hw
    rw [hM']
    refine (integral_map (f := fun x : W4 => w x * K' (fun i => x (π.symm i))) hT.aemeasurable (hw.meas.mul (hKm.comp hT')).aestronglyMeasurable).trans ?_
    refine integral_congr_ae ?_
    filter_upwards [hKe] with x hx
    simp only [Equiv.apply_symm_apply, hx]
  have i1 : Integrable (fun x : W4 => K' fun i => x (π.symm i)) M' := by
    refine (integrable_map_measure (hKm.comp hT').aestronglyMeasurable hT.aemeasurable).2 ?_
    refine (h2.congr hKe).congr (Eventually.of_forall fun x => ?_)
    simp only [Function.comp, Equiv.apply_symm_apply]
  have e2 : ∀ y, ∫ x, gx L4 y x * K' (fun i => x (π.symm i)) ∂M' = ∫ x, gx L4 y x * K x ∂M := by
    intro y
    have h4 : ∀ x : W4, gx L4 y (fun i => x (π i)) = gx L4 (fun i => y (π.symm i)) x := by
      intro x
      have e := Equiv.sum_comp π (fun i => ⟪x i, y (π.symm i)⟫_ℝ)
      simp only [Equiv.symm_apply_apply] at e
      rw [gx, gx, L4_apply, L4_apply, ← e]
    rw [e1 _ (gx4_bm y)]
    simp only [h4]
    rw [h3 _ (gx4_bm _), h3 _ (gx4_bm _), Quad_prod hr, Quad_prod hr]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact Equiv.prod_comp π.symm fun i => (R4 P).U (y i) f ω
  have := cm_uniq i1 h2 e2 hw
  rw [e1 w hw, h3 _ (hw.comp hT), h3 _ hw] at this
  exact this
end
end Dodecagonal
