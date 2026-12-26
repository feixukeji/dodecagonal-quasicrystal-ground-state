import Dodecagonal.Torus

/-! # Trigonometric polynomials as stationary fields over a torus -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex Flow
open scoped ENNReal InnerProductSpace

/-- A real trigonometric polynomial: frequencies `n i`, amplitudes `c i`, `i ∈ ι`, and the involution
`i ↦ neg i` which exchanges a frequency with its opposite. -/
structure Trig (d ι : Type*) where
  n : ι → d → ℤ
  c : ι → ℂ
  neg : ι → ι
  inj : Function.Injective n
  n_neg : ∀ i, n (neg i) = -n i
  c_neg : ∀ i, c (neg i) = (starRingEnd ℂ) (c i)

namespace Trig
variable {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq d] (T : Trig d ι) (b : d → ℂ)

/-- the complex form of the field -/
noncomputable def fC (l : Flow b) : ℂ := ∑ i, T.c i * ch (T.n i) l
/-- the field -/
noncomputable def f (l : Flow b) : ℝ := (T.fC b l).re

lemma neg_neg (i : ι) : T.neg (T.neg i) = i := T.inj (by rw [T.n_neg, T.n_neg, _root_.neg_neg])

/-- the involution as an equivalence -/
def negE : ι ≃ ι := ⟨T.neg, T.neg, T.neg_neg, T.neg_neg⟩

lemma fC_eq (l : Flow b) : T.fC b l = (T.f b l : ℂ) := by
  have h : (starRingEnd ℂ) (T.fC b l) = T.fC b l := by
    rw [fC, map_sum, ← Equiv.sum_comp T.negE]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (starRingEnd ℂ) (T.c (T.neg i) * ch (T.n (T.neg i)) l) = _
    rw [map_mul, T.c_neg, T.n_neg, ch_neg, Complex.conj_conj, Complex.conj_conj]
  rw [f]; exact (Complex.conj_eq_iff_re.1 h).symm

lemma fC_continuous : Continuous (T.fC b) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (ch_continuous _)

lemma f_continuous : Continuous (T.f b) := Complex.continuous_re.comp (T.fC_continuous b)

lemma f_bound (l : Flow b) : ‖T.f b l‖ ≤ ∑ i, ‖T.c i‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [norm_mul, ch_norm, mul_one]

lemma f_memLp {p : ℝ≥0∞} : MemLp (T.f b) p (haar b) :=
  MemLp.of_bound (T.f_continuous b).aestronglyMeasurable (∑ i, ‖T.c i‖) (Eventually.of_forall (T.f_bound b))

lemma ch_integrable (n : d → ℤ) : Integrable (ch n : Flow b → ℂ) (haar b) :=
  Integrable.of_bound (C := 1) (ch_continuous n).aestronglyMeasurable
    (Eventually.of_forall fun l => (ch_norm n l).le)

/-- the value of the field at the point `x` of the plane -/
lemma f_vadd (x : ℂ) (l : Flow b) :
    (T.f b (x +ᵥ l) : ℂ) = ∑ i, T.c i * (cexp ((⟪kv b (T.n i), x⟫_ℝ : ℂ) * I) * ch (T.n i) l) := by
  rw [← fC_eq, fC]
  exact Finset.sum_congr rfl fun i _ => by rw [ch_vadd]

theorem corr (x : ℂ) : ((∫ l, T.f b l * T.f b (x +ᵥ l) ∂(haar b) : ℝ) : ℂ)
    = ∑ i, (‖T.c i‖ ^ 2 : ℝ) * cexp ((⟪kv b (T.n i), x⟫_ℝ : ℂ) * I) := by
  classical
  rw [← integral_complex_ofReal]
  have e : ∀ l : Flow b, ((T.f b l * T.f b (x +ᵥ l) : ℝ) : ℂ)
      = ∑ i, ∑ j, (T.c j * T.c i * cexp ((⟪kv b (T.n i), x⟫_ℝ : ℂ) * I)) * ch (T.n j + T.n i) l := by
    intro l
    push_cast
    rw [f_vadd, ← fC_eq, fC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ch_add]; ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (ch_integrable b _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (ch_integrable b _).const_mul _]
  simp only [integral_const_mul, integral_ch]
  rw [Finset.sum_eq_single (T.neg i)]
  · rw [if_pos (by rw [T.n_neg, neg_add_cancel]), mul_one, T.c_neg, mul_comm ((starRingEnd ℂ) _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro j _ hj
    rw [if_neg, mul_zero]
    intro h
    apply hj; apply T.inj; rw [T.n_neg]; exact eq_neg_of_add_eq_zero_left h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The spectral measure of a trigonometric polynomial. -/
noncomputable def specM : Measure ℂ := ∑ i, ENNReal.ofReal (‖T.c i‖ ^ 2) • Measure.dirac (kv b (T.n i))

instance : IsFiniteMeasure (T.specM b) := by
  refine ⟨?_⟩
  rw [specM, Measure.finsetSum_apply]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  simp

theorem isSpectral : IsSpectral (haar b) (T.f b) (T.specM b) := by
  refine ⟨inferInstance, fun x => ?_⟩
  rw [T.corr, charFun_apply, specM, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  · intro i _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact integrable_dirac (by simp)

lemma sharp (h : ∀ i, T.c i ≠ 0 → kv b (T.n i) ∈ Kset) : SharpField (haar b) (T.f b) := by
  refine ⟨_, T.isSpectral b, ?_⟩
  rw [specM, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : T.c i = 0
  · simp [hi]
  · rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem (by simpa using h i hi)]; simp

theorem mean2 : ∫ l, T.f b l ^ 2 ∂(haar b) = ∑ i, ‖T.c i‖ ^ 2 := by
  have h := T.corr b 0
  simp only [zero_vadd, inner_zero_right, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← ofReal_sum] at h
  simp only [pow_two] at h ⊢
  exact_mod_cast h

theorem mean3 : ((∫ l, T.f b l ^ 3 ∂(haar b) : ℝ) : ℂ)
    = ∑ i, ∑ j, ∑ k, if T.n i + T.n j + T.n k = 0 then T.c i * T.c j * T.c k else 0 := by
  rw [← integral_complex_ofReal]
  have e : ∀ l : Flow b, ((T.f b l ^ 3 : ℝ) : ℂ)
      = ∑ i, ∑ j, ∑ k, (T.c i * T.c j * T.c k) * ch (T.n i + T.n j + T.n k) l := by
    intro l
    push_cast
    rw [← fC_eq, fC, pow_succ, pow_two, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ch_add, ch_add]; ring
  simp only [e]
  have hi : ∀ (c : ℂ) (n : d → ℤ), Integrable (fun l : Flow b => c * ch n l) (haar b) :=
    fun c n => (ch_integrable b _).const_mul _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hi _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_ch, mul_ite, mul_one, mul_zero]

theorem mean4 : ((∫ l, T.f b l ^ 4 ∂(haar b) : ℝ) : ℂ)
    = ∑ i, ∑ j, ∑ k, ∑ m, if T.n i + T.n j + T.n k + T.n m = 0 then T.c i * T.c j * T.c k * T.c m else 0 := by
  rw [← integral_complex_ofReal]
  have e : ∀ l : Flow b, ((T.f b l ^ 4 : ℝ) : ℂ)
      = ∑ i, ∑ j, ∑ k, ∑ m, (T.c i * T.c j * T.c k * T.c m) * ch (T.n i + T.n j + T.n k + T.n m) l := by
    intro l
    push_cast
    have e4 : ∀ S : ℂ, S ^ 4 = S * (S * (S * S)) := fun S => by ring
    rw [← fC_eq, fC, e4, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ch_add, ch_add, ch_add]; ring
  simp only [e]
  have hi : ∀ (c : ℂ) (n : d → ℤ), Integrable (fun l : Flow b => c * ch n l) (haar b) :=
    fun c n => (ch_integrable b _).const_mul _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun m _ => hi _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun m _ => hi _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun m _ => hi _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun m _ => hi _ _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_ch, mul_ite, mul_one, mul_zero]

end Trig
end Dodecagonal
