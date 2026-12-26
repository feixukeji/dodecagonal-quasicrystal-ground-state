import Dodecagonal.QC

/-! # Ergodic minimizers are dodecagonal quasicrystals -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex Flow
open scoped ENNReal InnerProductSpace

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)

lemma norm_sub_atom (ξ : ℂ) (g : X) : ‖g - R.atom ξ g‖ ^ 2 = ‖g‖ ^ 2 - ‖R.atom ξ g‖ ^ 2 := by
  have h1 : ⟪g - R.atom ξ g, R.atom ξ g⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero g _ (R.atom_mem ξ g)
  have h2 := norm_add_sq (𝕜 := ℂ) (g - R.atom ξ g) (R.atom ξ g)
  rw [sub_add_cancel, h1] at h2
  simp at h2
  linarith

lemma norm_sub_atoms (S : Finset ℂ) (g : X) :
    ‖g - ∑ k ∈ S, R.atom k g‖ ^ 2 = ‖g‖ ^ 2 - ∑ k ∈ S, ‖R.atom k g‖ ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    have h1 : R.atom k (g - ∑ l ∈ S, R.atom l g) = R.atom k g := by
      have h2 : ∀ l ∈ S, R.atom k (R.atom l g) = 0 := by
        intro l hl
        have hkl : k ≠ l := fun h => hk (h ▸ hl)
        have h3 : ⟪R.atom k (R.atom l g), R.atom k (R.atom l g)⟫_ℂ = 0 := by
          have h4 : ⟪R.atom l g - R.atom k (R.atom l g), R.atom k (R.atom l g)⟫_ℂ = 0 :=
            Submodule.starProjection_inner_eq_zero _ _ (R.atom_mem k _)
          rw [inner_sub_left, sub_eq_zero] at h4
          rw [← h4]; exact R.eig_orthogonal (Ne.symm hkl) (R.atom_mem l g) (R.atom_mem k _)
        exact inner_self_eq_zero.1 h3
      rw [R.atom_sub]
      have h5 : R.atom k (∑ l ∈ S, R.atom l g) = ∑ l ∈ S, R.atom k (R.atom l g) := map_sum _ _ _
      rw [h5, Finset.sum_eq_zero h2, sub_zero]
    have h6 := R.norm_sub_atom k (g - ∑ l ∈ S, R.atom l g)
    rw [h1, ih] at h6
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    have h7 : g - (R.atom k g + ∑ l ∈ S, R.atom l g) = g - ∑ l ∈ S, R.atom l g - R.atom k g := by abel
    rw [h7, h6]; ring

end Rep

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] {P : Measure Ω}

/-- `f` is the dodecagonal quasicrystal `tΨ_{θ,λ}` with fixed `θ` and uniformly distributed `λ`: the
phases are a stationary function `Λ` with uniform distribution on the 4-torus. -/
def IsQCField (P : Measure Ω) (t : ℝ) (f : Ω → ℝ) : Prop :=
  ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ Λ : Ω → Flow (gens w), Measurable Λ ∧ P.map Λ = haar (gens w) ∧
    (∀ x : ℂ, ∀ᵐ ω ∂P, Λ (x +ᵥ ω) = x +ᵥ Λ ω) ∧ ∀ᵐ ω ∂P, f ω = qcField t w (Λ ω)

lemma gens_eq (w : ℂ) (j : Fin 4) : gens w j = w * Dc ⟨j.1, by omega⟩ := by
  rw [gens, Dc_short _ (by simp; omega)]

lemma Dvec_bas (j : Fin 4) : Dvec ⟨j.1, by omega⟩ = bas j := by revert j; decide +kernel

lemma toCircle_hom (l : IV →+ Real.Angle) (v : IV) :
    ((l v).toCircle : ℂ) = ∏ j, ((l (bas j)).toCircle : ℂ) ^ vecZ v j := by
  conv_lhs => rw [bas_decomp v, map_sum]
  simp only [map_zsmul]
  rw [toCircle_sum_zsmul]
  simp only [Fin.prod_univ_four, Circle.coe_mul, Circle.coe_zpow]

lemma conj_chr_eq (k x : ℂ) : (starRingEnd ℂ) (chr k x) = cexp ((⟪k, x⟫_ℝ : ℂ) * I) := by
  rw [chr, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_neg, conj_ofReal, conj_I]; ring

lemma toCircle_phase (z : ℂ) (hz : z ≠ 0) :
    (AddCircle.toCircle ((z.arg / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ) = z / ‖z‖ := by
  have h1 : (AddCircle.toCircle ((z.arg / (2 * Real.pi) : ℝ) : UnitAddCircle)) = Circle.exp z.arg := by
    refine (AddCircle.toCircle_apply_mk _).trans ?_
    congr 1
    have := Real.pi_ne_zero
    field_simp
  rw [h1, Circle.coe_exp, eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hz), mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

section main
variable [MeasurableVAdd₂ ℂ Ω] [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] [ErgodicVAdd ℂ Ω P]

lemma M2_ampl {F : Lp ℂ 4 P} {ω : Ω} (h : IsAmp F (ampl F ω)) (S : Finset ℂ) :
    M2 S (ampl F ω) = ∑ k ∈ S, ‖incl P (at4 k F)‖ ^ 2 := Finset.sum_congr rfl fun k _ => by rw [h.norm]

lemma M2_qc {t : ℝ} {w : ℂ} (hw : ‖w‖ = 1) {a : ℂ → ℂ} (h : IsQC t w a) : M2 (starPts w) a = 24 * t ^ 2 := by
  obtain ⟨l, hl⟩ := h
  rw [M2, sum_starPts hw]
  simp [hl]

/-- the amplitudes in the case of equality are those of one star, the same for almost all points -/
theorem qc_structure {F : Lp ℂ 4 P} {t : ℝ} (ht : 0 < t)
    (h : ∀ᵐ ω ∂P, IsAmp F (ampl F ω) ∧ (‖incl P F‖ ^ 2 = ∑' u : StarI, M2 (starSet u) (ampl F ω)) ∧
      ∃ u₀ : StarI, (∀ u, u ≠ u₀ → M2 (starSet u) (ampl F ω) = 0) ∧ IsQC t (dir u₀) (ampl F ω)) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ (∀ᵐ ω ∂P, IsQC t w (ampl F ω)) ∧ F = ∑ i, at4 (w * Dc i) F := by
  obtain ⟨ω₀, h0, h1, u₀, h2, h3⟩ := h.exists
  refine ⟨dir u₀, norm_dir u₀, ?_, ?_⟩
  · filter_upwards [h] with ω hω
    obtain ⟨g0, _, u₁, _, g3⟩ := hω
    have e : u₁ = u₀ := by
      by_contra hne
      have h4 := h2 u₁ hne
      rw [M2_ampl h0, ← M2_ampl g0, starSet, M2_qc (norm_dir u₁) g3] at h4
      have : 0 < 24 * t ^ 2 := by positivity
      linarith
    rw [← e]; exact g3
  · rw [tsum_eq_single u₀ h2, M2_ampl h0] at h1
    have h4 := (R2 P).norm_sub_atoms (starSet u₀) (incl P F)
    simp only [← incl_at4] at h4
    rw [h1, sub_self, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, ← map_sum] at h4
    have h5 := incl_injective h4
    rw [starSet, sum_starPts (norm_dir u₀)] at h5
    exact h5

/-- From the amplitudes to the field. -/
theorem isQCField_of_structure {f : Ω → ℝ} (hf : MemLp f 4 P) {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : ‖w‖ = 1)
    (h1 : ∀ᵐ ω ∂P, IsQC t w (ampl (toL4 hf) ω)) (h2 : toL4 hf = ∑ i, at4 (w * Dc i) (toL4 hf)) :
    IsQCField P t f := by
  set F := toL4 hf with hF
  let z : Fin 4 → Ω → ℂ := fun j ω => (at4 (gens w j) F : Ω → ℂ) ω
  let Λ : Ω → Flow (gens w) := fun ω j => (((z j ω).arg / (2 * Real.pi) : ℝ) : UnitAddCircle)
  have hz : ∀ j, Measurable (z j) := fun j => (Lp.stronglyMeasurable _).measurable
  have hΛ : Measurable Λ := by
    refine measurable_pi_iff.2 fun j => ?_
    exact AddCircle.measurable_mk'.comp ((Complex.measurable_arg.comp (hz j)).div_const _)
  -- the amplitudes at a generic point are the values of the eigenfunctions
  have e1 : ∀ᵐ ω ∂P, ∃ l : IV →+ Real.Angle, ∀ i, (at4 (w * Dc i) F : Ω → ℂ) ω = (t : ℂ) * ((l (Dvec i)).toCircle : ℂ) := by
    filter_upwards [h1] with ω hω
    obtain ⟨l, hl⟩ := hω
    refine ⟨l, fun i => ?_⟩
    rw [← hl i]
    have hne : ampl F ω (w * Dc i) ≠ 0 := by
      rw [hl i]; exact mul_ne_zero (by exact_mod_cast ht.ne') (Circle.coe_ne_zero _)
    unfold ampl at hne ⊢
    split_ifs with h0
    · rw [if_pos h0] at hne; exact absurd rfl hne
    · rfl
  have e2 : ∀ᵐ ω ∂P, ∀ j, z j ω ≠ 0 ∧ ‖z j ω‖ = t := by
    filter_upwards [e1] with ω ⟨l, hl⟩ j
    have h3 : z j ω = (t : ℂ) * ((l (bas j)).toCircle : ℂ) := by
      change (at4 (gens w j) F : Ω → ℂ) ω = _
      rw [gens_eq, hl, Dvec_bas]
    rw [h3]
    refine ⟨mul_ne_zero (by exact_mod_cast ht.ne') (Circle.coe_ne_zero _), ?_⟩
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have e3 : ∀ᵐ ω ∂P, ∀ j, (AddCircle.toCircle (Λ ω j) : ℂ) = z j ω / t := by
    filter_upwards [e2] with ω h j
    rw [← (h j).2]; exact toCircle_phase _ (h j).1
  have e4 : ∀ x : ℂ, ∀ᵐ ω ∂P, Λ (x +ᵥ ω) = x +ᵥ Λ ω := by
    intro x
    have h4 : ∀ᵐ ω ∂P, ∀ j, z j (x +ᵥ ω) = (starRingEnd ℂ) (chr (gens w j) x) * z j ω :=
      ae_all_iff.2 fun j => (at4_isEig (gens w j) F).eig x
    filter_upwards [e3, ae_shift P x e3, h4] with ω g1 g2 g3
    funext j
    apply AddCircle.injective_toCircle one_ne_zero
    apply Circle.ext
    refine (g2 j).trans ?_
    rw [g3 j]
    change _ = ((AddCircle.toCircle (shift (gens w) x j + Λ ω j) : Circle) : ℂ)
    rw [AddCircle.toCircle_add, Circle.coe_mul, g1 j]
    have h5 : ((AddCircle.toCircle (shift (gens w) x j) : Circle) : ℂ) = (starRingEnd ℂ) (chr (gens w j) x) := by
      rw [shift]
      have h6 : AddCircle.toCircle ((⟪gens w j, x⟫_ℝ / (2 * Real.pi) : ℝ) : UnitAddCircle) = Circle.exp ⟪gens w j, x⟫_ℝ := by
        refine (AddCircle.toCircle_apply_mk _).trans ?_
        congr 1
        have := Real.pi_ne_zero
        field_simp
      rw [h6, Circle.coe_exp, conj_chr_eq]
    rw [h5]; ring
  refine ⟨w, hw, Λ, hΛ, ?_, e4, ?_⟩
  · -- the law of the phases
    have : IsProbabilityMeasure (P.map Λ) := ⟨by
      rw [Measure.map_apply hΛ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine Flow.measure_ext fun n => ?_
    rw [integral_map hΛ.aemeasurable (ch_continuous n).aestronglyMeasurable, integral_ch]
    by_cases hn : n = 0
    · subst hn; simp [ch_zero]
    · rw [if_neg hn]
      have h5 : IsEig P (kv (gens w) n) fun ω => ch n (Λ ω) := by
        refine ⟨((ch_continuous n).measurable.comp hΛ).aestronglyMeasurable, ⟨1, Eventually.of_forall fun ω => (ch_norm n _).le⟩, fun x => ?_⟩
        filter_upwards [e4 x] with ω g1
        rw [g1, ch_vadd, conj_chr_eq]
      exact h5.integral_zero fun h0 => hn (gens_indep (norm_ne_zero_iff.1 (by rw [hw]; norm_num)) n h0)
  · have h6 : ∀ᵐ ω ∂P, (F : Ω → ℂ) ω = ∑ i, (at4 (w * Dc i) F : Ω → ℂ) ω := by
      conv in (F : Ω → ℂ) _ => rw [h2]
      exact sum_coe _ _
    filter_upwards [e1, e3, h6, toL4_coe hf] with ω ⟨l, hl⟩ g1 g2 g3
    apply Complex.ofReal_injective
    rw [← g3, ← hF, g2]
    refine Eq.trans ?_ ((qcT t).fC_eq (gens w) (Λ ω))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hl i]
    change _ = (t : ℂ) * ch (vecZ (Dvec i)) (Λ ω)
    rw [toCircle_hom, ch_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [g1 j]
    congr 1
    change _ = (at4 (gens w j) F : Ω → ℂ) ω / t
    rw [gens_eq, hl, Dvec_bas, mul_div_cancel_left₀]
    exact_mod_cast ht.ne'

end main

/-! ### Converse -/
section converse
variable {t : ℝ} {f : Ω → ℝ}

lemma IsQCField.mean (h : IsQCField P t f) (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ w, ‖w‖ = 1 ∧ ∫ ω, g (f ω) ∂P = ∫ l, g (qcField t w l) ∂(haar (gens w)) := by
  obtain ⟨w, hw, Λ, h1, h2, h3, h4⟩ := h
  refine ⟨w, hw, ?_⟩
  rw [← h2]
  refine Eq.trans ?_ (integral_map h1.aemeasurable (hg.comp ((qcT t).f_continuous _)).aestronglyMeasurable).symm
  refine integral_congr_ae ?_
  filter_upwards [h4] with ω h; rw [h]; rfl

/-- a quasicrystal field has energy `e(r)` -/
theorem IsQCField.energy (h : IsQCField P t f) : energyF P (rOf t) f = eOf t := by
  obtain ⟨w, _, h1⟩ := h.mean (fun s => rOf t * s ^ 2 - s ^ 3 + s ^ 4) (by fun_prop)
  rw [energyF, h1]; exact qc_energy t w

lemma IsQCField.memLp (h : IsQCField P t f) [IsProbabilityMeasure P] {p : ℝ≥0∞} : MemLp f p P := by
  obtain ⟨w, hw, Λ, h1, h2, h3, h4⟩ := h
  have h5 : MemLp (qcField t w) p (P.map Λ) := by rw [h2]; exact qc_memLp t w
  have h6 := h5.comp_of_map h1.aemeasurable
  exact h6.ae_eq (h4.mono fun ω h => h.symm)

theorem IsQCField.sharp [MeasurableVAdd₂ ℂ Ω] [VAddInvariantMeasure ℂ Ω P] (h : IsQCField P t f) : SharpField P f := by
  obtain ⟨w, hw, Λ, h1, h2, h3, h4⟩ := h
  obtain ⟨μ, h5, h6⟩ := qc_sharp t hw
  refine ⟨μ, ⟨h5.finite, fun x => ?_⟩, h6⟩
  rw [h5.corr, ← h2]
  congr 1
  have hc : Continuous fun l : Flow (gens w) => qcField t w l * qcField t w (x +ᵥ l) :=
    ((qcT t).f_continuous _).mul (((qcT t).f_continuous _).comp (continuous_const_vadd x))
  rw [integral_map h1.aemeasurable hc.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [h4, ae_shift P x h4, h3 x] with ω g1 g2 g3
  rw [g1, g2, g3]

lemma ae_orbit [MeasurableVAdd₂ ℂ Ω] [SFinite P] [VAddInvariantMeasure ℂ Ω P] {p : Ω → Prop}
    (h : ∀ᵐ ω ∂P, p ω) (ν : Measure ℂ := volume) [SFinite ν] : ∀ᵐ ω ∂P, ∀ᵐ x ∂ν, p (x +ᵥ ω) := by
  let N := toMeasurable P {ω | ¬ p ω}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact h
  have hm : MeasurableSet {z : Ω × ℂ | ¬ (z.2 +ᵥ z.1 ∈ N)} :=
    ((MeasurableVAdd₂.measurable_vadd.comp measurable_swap) hN).compl
  have h1 : ∀ᵐ x ∂ν, ∀ᵐ ω ∂P, ¬ (x +ᵥ ω ∈ N) := Eventually.of_forall fun x => by
    rw [ae_iff]; simp only [not_not]
    exact ((mp_vadd P x).measure_preimage hN.nullMeasurableSet).trans hN0
  have h2 := (Measure.ae_ae_comm (μ := P) (ν := ν) hm).2 h1
  filter_upwards [h2] with ω h3
  filter_upwards [h3] with x h4
  by_contra h5
  exact h4 (subset_toMeasurable _ _ h5)

/-- The sample functions of a quasicrystal field are the functions `tΨ_{θ,λ}`. -/
theorem IsQCField.samples [MeasurableVAdd₂ ℂ Ω] [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
    (h : IsQCField P t f) :
    ∃ w, ‖w‖ = 1 ∧ ∀ᵐ ω ∂P, ∃ l : IV →+ Real.Angle, ∀ᵐ x : ℂ, f (x +ᵥ ω) = t * Psi w l x := by
  obtain ⟨w, hw, Λ, h1, h2, h3, h4⟩ := h
  refine ⟨w, hw, ?_⟩
  have key : ∀ᵐ ω ∂P, ∀ᵐ x : ℂ, f (x +ᵥ ω) = qcField t w (x +ᵥ Λ ω) := by
    have hm : MeasurableSet {z : Ω × ℂ | Λ (z.2 +ᵥ z.1) = z.2 +ᵥ Λ z.1} :=
      measurableSet_eq_fun (h1.comp (MeasurableVAdd₂.measurable_vadd.comp measurable_swap))
        (MeasurableVAdd₂.measurable_vadd.comp (measurable_snd.prodMk (h1.comp measurable_fst)))
    have h5 := (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure ℂ)) hm).2 (Eventually.of_forall h3)
    filter_upwards [h5, ae_orbit h4] with ω g1 g2
    filter_upwards [g1, g2] with x k1 k2
    rw [k2, k1]
  filter_upwards [key] with ω h
  refine ⟨homOf (Λ ω), ?_⟩
  filter_upwards [h] with x hx
  rw [hx, qcField_vadd]

end converse

/-! ### Theorem 1.1 for ergodic fields -/
section thm
variable [MeasurableVAdd₂ ℂ Ω] [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] [ErgodicVAdd ℂ Ω P]
  {f : Ω → ℝ}

theorem ergodic_min_a (hf : MemLp f 4 P) (hs : SharpField P f) {t : ℝ} (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) :
    energyF P (rOf t) f = eOf t ↔ IsQCField P t f := by
  refine ⟨fun he => ?_, fun h => h.energy⟩
  have ht : 0 < t := by linarith
  rw [energyF_eq hf] at he
  have h1 : ∀ᵐ ω ∂P, IsAmp (toL4 hf) (ampl (toL4 hf) ω) ∧ (‖incl P (toL4 hf)‖ ^ 2 = ∑' u : StarI, M2 (starSet u) (ampl (toL4 hf) ω)) ∧
      ∃ u₀ : StarI, (∀ u, u ≠ u₀ → M2 (starSet u) (ampl (toL4 hf) ω) = 0) ∧ IsQC t (dir u₀) (ampl (toL4 hf) ω) := by
    filter_upwards [field_starBound hf hs] with ω ⟨g1, g2⟩
    refine ⟨g1, ?_⟩
    rw [m2_eq]
    exact (g2.case_a h4 h5).2 he
  obtain ⟨w, hw, g1, g2⟩ := qc_structure ht h1
  exact isQCField_of_structure hf ht hw g1 g2

theorem ergodic_min_b (hf : MemLp f 4 P) (hs : SharpField P f) :
    energyF P (16 / 141) f = 0 ↔ (f =ᵐ[P] 0 ∨ IsQCField P (4 / 141) f) := by
  constructor
  · intro he
    rw [energyF_eq hf] at he
    by_cases h0 : ∫ ω, f ω ^ 2 ∂P = 0
    · left
      have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (f ω)) (int2 hf)).1 h0
      filter_upwards [h2] with ω h; simpa using h
    · right
      have h1 : ∀ᵐ ω ∂P, IsAmp (toL4 hf) (ampl (toL4 hf) ω) ∧ (‖incl P (toL4 hf)‖ ^ 2 = ∑' u : StarI, M2 (starSet u) (ampl (toL4 hf) ω)) ∧
          ∃ u₀ : StarI, (∀ u, u ≠ u₀ → M2 (starSet u) (ampl (toL4 hf) ω) = 0) ∧ IsQC (4 / 141) (dir u₀) (ampl (toL4 hf) ω) := by
        filter_upwards [field_starBound hf hs] with ω ⟨g1, g2⟩
        refine ⟨g1, ?_⟩
        rw [m2_eq]
        exact ((g2.case_b).2 he).resolve_left h0
      obtain ⟨w, hw, g1, g2⟩ := qc_structure (by norm_num) h1
      exact isQCField_of_structure hf (by norm_num) hw g1 g2
  · rintro (h | h)
    · rw [energyF, integral_congr_ae (g := fun _ => 0)]
      · simp
      · filter_upwards [h] with ω h; simp [h]
    · have := h.energy; rwa [rOf_four, eOf_four] at this

end thm
end Dodecagonal
