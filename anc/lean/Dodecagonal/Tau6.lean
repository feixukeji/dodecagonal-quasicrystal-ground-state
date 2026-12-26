import Dodecagonal.Tau5
import Dodecagonal.MatPos

/-! # Positivity of matrix symbols of any size -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace
open Rep

/-- a real matrix which is a sum of squares pairs nonnegatively with a matrix that is nonnegative on real vectors -/
lemma schur_real {ι : Type*} [Fintype ι] {A d : ι → ι → ℝ} (hA : (Matrix.of A).PosSemidef) (hd : ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * d i j) :
    0 ≤ ∑ i, ∑ j, A i j * d i j := by
  obtain ⟨m, a, ha⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hA
  have e : ∀ i j, A i j = ∑ l, a l i * a l j := by
    intro i j
    have := congrFun (congrFun ha i) j
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using this
  have : ∑ i, ∑ j, A i j * d i j = ∑ l, ∑ i, ∑ j, a l i * a l j * d i j := by
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  rw [this]
  exact Finset.sum_nonneg fun l _ => hd (a l)

section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)

lemma dens_nonneg_ae {ι : Type*} [Fintype ι] {ν : Measure ℂ} [IsFiniteMeasure ν] {d : ι → ι → ℂ → ℝ} (hd : ∀ i j, Integrable (d i j) ν)
    (h : ∀ (c : ι → ℝ) (B : Set ℂ), MeasurableSet B → 0 ≤ ∑ i, ∑ j, c i * c j * ∫ s in B, d i j s ∂ν) :
    ∀ᵐ s ∂ν, ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * d i j s := by
  have h1 : ∀ c : ι → ℚ, ∀ᵐ s ∂ν, 0 ≤ ∑ i, ∑ j, (c i : ℝ) * (c j : ℝ) * d i j s := by
    intro c
    refine ae_nonneg_of_forall_setIntegral_nonneg (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hd i j).const_mul _) fun B hB _ => ?_
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((hd i j).const_mul _).integrableOn]
    have : ∀ i, ∫ s in B, ∑ j, (c i : ℝ) * (c j : ℝ) * d i j s ∂ν = ∑ j, (c i : ℝ) * (c j : ℝ) * ∫ s in B, d i j s ∂ν := fun i => by
      rw [integral_finsetSum _ fun j _ => ((hd i j).const_mul _).integrableOn]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    simp only [this]
    exact h (fun i => (c i : ℝ)) B hB
  filter_upwards [ae_all_iff.2 h1] with s hs c
  have hD : DenseRange fun c : ι → ℚ => fun i => (c i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have hC : IsClosed {c : ι → ℝ | 0 ≤ ∑ i, ∑ j, c i * c j * d i j s} := isClosed_le continuous_const (by fun_prop)
  exact hD.induction_on (p := fun c => 0 ≤ ∑ i, ∑ j, c i * c j * d i j s) c hC hs

theorem matpos_gen {ι : Type*} [Fintype ι] (v : ι → X) (A : ι → ι → ℂ → ℝ) (hb : ∀ i j, Bmu fun s => (A i j s : ℂ)) (hA : ∀ s, (Matrix.of fun i j => A i j s).PosSemidef) :
    0 ≤ (∑ i, ∑ j, ⟪v i, R.sp (v j) fun s => (A i j s : ℂ)⟫_ℂ).re := by
  classical
  set ν : Measure ℂ := ∑ j, R.spec (v j) with hν
  have hνf : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hac : ∀ i, R.spec (v i) ≪ ν := fun i s hs => by
    rw [hν, Measure.finsetSum_apply] at hs
    exact (Finset.sum_eq_zero_iff.1 hs) i (Finset.mem_univ i)
  haveI hL : ∀ i, (R.spec (v i)).HaveLebesgueDecomposition ν := fun i => Measure.haveLebesgueDecomposition_of_finiteMeasure
  choose D hD hD2 using fun i j => exists_cross R (v i) (v j)
  set d : ι → ι → ℂ → ℂ := fun i j s => ((R.spec (v j)).rnDeriv ν s).toReal • D i j s with hd
  have hdi : ∀ i j, Integrable (d i j) ν := fun i j => (integrable_rnDeriv_smul_iff (hac j)).2 (MemLp.integrable (q := 2) one_le_two (hD i j))
  have hdm : ∀ i j m, Bmu m → Integrable (fun s => m s * d i j s) ν := fun i j m hm => by
    obtain ⟨h1, C, hC⟩ := hm
    exact (hdi i j).bdd_mul (c := C) h1.aestronglyMeasurable (Eventually.of_forall hC)
  have key : ∀ i j m, Bmu m → ⟪v i, R.sp (v j) m⟫_ℂ = ∫ s, m s * d i j s ∂ν := by
    intro i j m hm
    rw [hD2 i j m (hm.memLp _), ← integral_rnDeriv_smul (hac j)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hd, Complex.real_smul]; ring
  have h1 : ∀ᵐ s ∂ν, ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * (d i j s).re := by
    refine dens_nonneg_ae (fun i j => (hdi i j).re) fun c B hB => ?_
    have h2 : ∀ i j, ∫ s in B, (d i j s).re ∂ν = (⟪v i, R.sp (v j) (ind B)⟫_ℂ).re := by
      intro i j
      rw [key i j _ (ind_bmu hB)]
      have : ∀ s, ind B s * d i j s = B.indicator (d i j) s := fun s => by by_cases h : s ∈ B <;> simp [ind, h]
      simp only [this]
      rw [integral_indicator hB]
      exact (integral_re (𝕜 := ℂ) (hdi i j).integrableOn)
    have h3 : (∑ i, ∑ j, c i * c j * ∫ s in B, (d i j s).re ∂ν) = (⟪∑ i, (c i : ℂ) • v i, R.sp (∑ j, (c j : ℂ) • v j) (ind B)⟫_ℂ).re := by
      rw [sp_vfsum _ (ind_bmu hB), sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h2, R.sp_vsmul (ind_bmu hB), inner_smul_left, inner_smul_right, conj_ofReal, ← mul_assoc, ← ofReal_mul, re_ofReal_mul]
    rw [h3]
    set u := ∑ i, (c i : ℂ) • v i
    have h4 : R.sp u (ind B) = R.sp u fun k => (starRingEnd ℂ) (ind B k) * ind B k := by
      congr 1; funext k; by_cases h : k ∈ B <;> simp [ind, h]
    rw [h4, ← R.inner_sp_sp (ind_bmu hB) (ind_bmu hB)]
    exact inner_self_nonneg (𝕜 := ℂ)
  simp only [key _ _ _ (hb _ _)]
  rw [Complex.re_sum]
  have h5 : ∀ i j, (∫ s, (A i j s : ℂ) * d i j s ∂ν).re = ∫ s, A i j s * (d i j s).re ∂ν := by
    intro i j
    have := integral_re (𝕜 := ℂ) (hdm i j _ (hb i j))
    refine this.symm.trans (integral_congr_ae (Eventually.of_forall fun s => ?_))
    exact re_ofReal_mul _ _
  simp only [Complex.re_sum, h5]
  have h6 : ∀ i j, Integrable (fun s => A i j s * (d i j s).re) ν := fun i j => by
    refine (hdm i j _ (hb i j)).re.congr (Eventually.of_forall fun s => ?_)
    exact re_ofReal_mul _ _
  have h7 : ∑ i, ∑ j, ∫ s, A i j s * (d i j s).re ∂ν = ∫ s, ∑ i, ∑ j, A i j s * (d i j s).re ∂ν := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h6 i j]
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => h6 i j).symm
  rw [h7]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h1] with s hs
  exact schur_real (hA s) hs
end
end Dodecagonal
