import Dodecagonal.BoundedThm

/-! # Theorem 1.2 (d): the transition for finite penalty -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Flow
set_option maxRecDepth 4000
open scoped InnerProductSpace ENNReal

/-- the energies of the stationary fields with `|φ| ≤ M` -/
def bddEnergies (M r C : ℝ) : Set EReal := {e | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : AddAction ℂ Ω) (_ : MeasurableVAdd₂ ℂ Ω) (P : Measure Ω)
  (_ : IsProbabilityMeasure P) (_ : VAddInvariantMeasure ℂ Ω P) (φ : Ω → ℝ), AEStronglyMeasurable φ P ∧ (∀ᵐ ω ∂P, |φ ω| ≤ M) ∧ e = energyC P r C φ}

/-- the infimum of `E_{r,C}` over the fields with `|φ| ≤ M` -/
noncomputable def Einf (M r C : ℝ) : EReal := sInf (bddEnergies M r C)

/-- `r_c(C)`: the supremum of those `r` for which the infimum of `E_{r,C}` over the fields with `|φ| ≤ M` is negative -/
noncomputable def rc (M C : ℝ) : ℝ := sSup {r | Einf M r C < 0}

/-- `a₁ = e₁(4/141) / (24 (4/141)²)` -/
noncomputable def a1 : ℝ := e1 (4 / 141) / (24 * (4 / 141) ^ 2)

lemma a1_pos : 0 < a1 := div_pos (e1_pos (by norm_num)) (by norm_num)

theorem a1_approx : |a1 - 50366 / 10 ^ 7| < 1 / 10 ^ 7 := by
  have h1 : (1.7320508075688772 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √3 < (1.7320508075688773 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have e : a1 = (215577504693114184796 / 439004436445592406675) + (-123187145538922391312 / 439004436445592406675) * √3 := by
    rw [a1, e1]; ring
  rw [e, abs_lt]
  constructor
  · have : (-(1 / 10 ^ 7) : ℝ) + 50366 / 10 ^ 7 < (215577504693114184796 / 439004436445592406675) + (-123187145538922391312 / 439004436445592406675) * 1.7320508075688773 := by norm_num
    linarith
  · have : (215577504693114184796 / 439004436445592406675 : ℝ) + (-123187145538922391312 / 439004436445592406675) * 1.7320508075688772 < 1 / 10 ^ 7 + 50366 / 10 ^ 7 := by norm_num
    linarith

section
variable {Ω : Type u} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {φ : Ω → ℝ}
lemma energyC_shift (hf : MemLp φ 4 P) (r r' C : ℝ) : energyC P r C φ = energyC P r' C φ + (((r - r') * ∫ ω, φ ω ^ 2 ∂P : ℝ) : EReal) := by
  rw [energyC, energyC, add_assoc, ← EReal.coe_add]
  congr 2
  rw [energyF_eq hf, energyF_eq hf]; ring
end

lemma rOf0 : rOf (4 / 141) = 16 / 141 := by rw [rOf]; norm_num
lemma eOf0 : eOf (4 / 141) = 0 := by rw [eOf]; norm_num

/-- `E_{r,C}(φ) ≥ (r - 16/141 - K/C) 𝔼φ²` for `|φ| ≤ M` -/
theorem lower_d {M : ℝ} (hM : 0 ≤ M) : ∃ K C₀ : ℝ, 0 < K ∧ 1 ≤ C₀ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ), AEStronglyMeasurable φ P → (∀ᵐ ω ∂P, |φ ω| ≤ M) →
      ∀ C : ℝ, C₀ ≤ C → ∀ r : ℝ, (((r - 16 / 141 - K / C) * ∫ ω, φ ω ^ 2 ∂P : ℝ) : EReal) ≤ energyC P r C φ := by
  obtain ⟨K, C₀, hK, hC₀, h⟩ := bdd_lower.{u} hM
  refine ⟨K + 1, C₀, by linarith, hC₀, fun Ω _ _ _ P _ _ φ hφ hb C hC r => ?_⟩
  have h1 := h Ω P φ hφ hb (4 / 141) le_rfl (by norm_num) C hC
  rw [rOf0, eOf0] at h1
  rw [energyC_shift (MemLp.of_bound hφ M hb) r (16 / 141) C]
  refine le_trans ?_ (add_le_add_left h1 _)
  rw [← EReal.coe_add]
  refine EReal.coe_le_coe_iff.2 ?_
  have h2 : 0 ≤ ∫ ω, φ ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h3 : K / C ≤ (K + 1) / C := div_le_div_of_nonneg_right (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h3 h2]

lemma tri_m2' {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (a : ℝ) : 24 * t ^ 2 ≤ ∫ l, triF t a l ^ 2 ∂(haar (gens 1)) ∧ ∫ l, triF t a l ^ 2 ∂(haar (gens 1)) ≤ 24 * t ^ 2 + a ^ 2 * Bw ^ 2 := by
  have cq : Continuous fun l : Flow (gens 1) => qcField t 1 l := (qcT _).f_continuous _
  have cc : Continuous fun l : Flow (gens 1) => (corT t).f (gens 1) l := (corT _).f_continuous _
  have e : ∫ l, triF t a l ^ 2 ∂(haar (gens 1)) = 24 * t ^ 2 + a ^ 2 * ∫ l, (corT t).f (gens 1) l ^ 2 ∂(haar (gens 1)) := by
    have e1 : ∀ l, triF t a l ^ 2 = (qcField t 1 l ^ 2 + (2 * a) * (qcField t 1 l * (corT t).f (gens 1) l)) + a ^ 2 * (corT t).f (gens 1) l ^ 2 := by
      intro l
      rw [triF_eq]; ring
    have i1 : Integrable (fun l => qcField t 1 l ^ 2) (haar (gens 1)) := cint (cq.pow 2)
    have i2 : Integrable (fun l => (2 * a) * (qcField t 1 l * (corT t).f (gens 1) l)) (haar (gens 1)) := cint (continuous_const.mul (cq.mul cc))
    have i3 : Integrable (fun l => a ^ 2 * (corT t).f (gens 1) l ^ 2) (haar (gens 1)) := cint (continuous_const.mul (cc.pow 2))
    have i4 : Integrable (fun l => qcField t 1 l ^ 2 + (2 * a) * (qcField t 1 l * (corT t).f (gens 1) l)) (haar (gens 1)) := i1.add i2
    simp only [e1]
    rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, cross1, qc_mean2]; ring
  have h2 : 0 ≤ ∫ l, (corT t).f (gens 1) l ^ 2 ∂(haar (gens 1)) := integral_nonneg fun l => sq_nonneg _
  have h3 : ∀ l, (corT t).f (gens 1) l ^ 2 ≤ Bw ^ 2 := by
    intro l; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (cor_le h0 h1 l) 2
  have h4 : ∫ l, (corT t).f (gens 1) l ^ 2 ∂(haar (gens 1)) ≤ Bw ^ 2 := by
    have := integral_mono (μ := haar (gens 1)) (cint (cc.pow 2)) (integrable_const (Bw ^ 2)) h3
    simpa using this
  rw [e]
  constructor <;> nlinarith [mul_nonneg (sq_nonneg a) h2, mul_le_mul_of_nonneg_left h4 (sq_nonneg a)]
lemma tri_m2 (a : ℝ) : 24 * (4 / 141) ^ 2 ≤ ∫ l, triF (4 / 141) a l ^ 2 ∂(haar (gens 1)) ∧ ∫ l, triF (4 / 141) a l ^ 2 ∂(haar (gens 1)) ≤ 24 * (4 / 141) ^ 2 + a ^ 2 * Bw ^ 2 :=
  tri_m2' (by norm_num) (by norm_num) a

/-- the energy of the trial field of Proposition 9.1 at a nearby value of `r` -/
lemma tri_energy {C : ℝ} (hC : 1 ≤ C) (r : ℝ) : energyC (haar (gens 1)) r C (triF (4 / 141) (1 / C))
    ≤ ((-e1 (4 / 141) / C + Kup / C ^ 2 + (r - 16 / 141) * ∫ l, triF (4 / 141) (1 / C) l ^ 2 ∂(haar (gens 1)) : ℝ) : EReal) := by
  rw [energyC_shift (triF_memLp _ _) r (16 / 141) C, EReal.coe_add]
  refine add_le_add_left ?_ _
  have := triF_energy (t := 4 / 141) (by norm_num) (by norm_num) hC
  rw [rOf0, eOf0] at this
  exact this.trans (EReal.coe_le_coe_iff.2 (by ring_nf; exact le_rfl))

lemma tri_mem {M C : ℝ} (hM : 1 ≤ M) (hC : 4 * Bw + 1 ≤ C) (r : ℝ) : energyC (haar (gens 1)) r C (triF (4 / 141) (1 / C)) ∈ bddEnergies M r C := by
  have hB := Bw_nonneg
  have hC0 : 0 < C := by linarith
  refine ⟨_, _, _, inferInstance, haar (gens 1), inferInstance, inferInstance, triF (4 / 141) (1 / C), (triF_memLp (p := 4) _ _).aestronglyMeasurable, Eventually.of_forall fun l => ?_, rfl⟩
  refine (triF_le (by norm_num) (by norm_num) (by positivity) l).trans (le_trans ?_ hM)
  have : 1 / C * Bw ≤ 1 / 4 := by rw [div_mul_eq_mul_div, div_le_iff₀ hC0]; linarith
  linarith

/-- the constant of the lower bound of `r_c` -/
noncomputable def Kd : ℝ := (Kup + a1 * Bw ^ 2) / (24 * (4 / 141) ^ 2)

lemma e1_a1 : e1 (4 / 141) = a1 * (24 * (4 / 141) ^ 2) := by rw [a1]; field_simp

lemma tri_neg {C r : ℝ} (hC : 1 ≤ C) (hC' : Kup / e1 (4 / 141) < C) (hr : r < 16 / 141 + a1 / C - Kd / C ^ 2) :
    energyC (haar (gens 1)) r C (triF (4 / 141) (1 / C)) < 0 := by
  refine (tri_energy hC r).trans_lt ?_
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
  obtain ⟨m1, m2⟩ := tri_m2 (1 / C)
  set m := ∫ l, triF (4 / 141) (1 / C) l ^ 2 ∂(haar (gens 1))
  have hC0 : 0 < C := by linarith
  have he := e1_pos (t := 4 / 141) (by norm_num)
  have ha := a1_pos
  have hK := Kup_nonneg
  rcases le_total r (16 / 141) with h | h
  · have h1 : (r - 16 / 141) * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_trans (by norm_num) m1)
    have h2 : Kup / C ^ 2 < e1 (4 / 141) / C := by
      rw [div_lt_iff₀ he] at hC'
      rw [div_lt_div_iff₀ (by positivity) hC0]
      nlinarith
    have : -e1 (4 / 141) / C = -(e1 (4 / 141) / C) := by ring
    linarith
  · have h1 : (r - 16 / 141) * m ≤ (r - 16 / 141) * (24 * (4 / 141) ^ 2 + (1 / C) ^ 2 * Bw ^ 2) := mul_le_mul_of_nonneg_left m2 (by linarith)
    have h2 : (r - 16 / 141) * (24 * (4 / 141) ^ 2) < (a1 / C - Kd / C ^ 2) * (24 * (4 / 141) ^ 2) := mul_lt_mul_of_pos_right (by linarith) (by norm_num)
    have h3 : (a1 / C - Kd / C ^ 2) * (24 * (4 / 141) ^ 2) = e1 (4 / 141) / C - (Kup + a1 * Bw ^ 2) / C ^ 2 := by rw [e1_a1, Kd]; field_simp
    have hKd : 0 ≤ Kd := by unfold Kd; positivity
    have h4 : (r - 16 / 141) * ((1 / C) ^ 2 * Bw ^ 2) ≤ a1 * Bw ^ 2 / C ^ 2 := by
      have h5 : r - 16 / 141 ≤ a1 := by
        have : a1 / C ≤ a1 := div_le_self ha.le hC
        have : 0 ≤ Kd / C ^ 2 := by positivity
        linarith
      have e : a1 * Bw ^ 2 / C ^ 2 = a1 * ((1 / C) ^ 2 * Bw ^ 2) := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_right h5 (by positivity)
    have e2 : (Kup + a1 * Bw ^ 2) / C ^ 2 = Kup / C ^ 2 + a1 * Bw ^ 2 / C ^ 2 := by ring
    have : -e1 (4 / 141) / C = -(e1 (4 / 141) / C) := by ring
    rw [mul_add] at h1
    linarith

/-- **Theorem 1.2 (d)**, position of the transition:
`16/141 + a₁/C - K_M/C² ≤ r_c(C) ≤ 16/141 + K_M/C` with `a₁ ≈ 0.0050366` (`a1_approx`). -/
theorem theorem_1_2_d {M : ℝ} (hM : 1 ≤ M) : ∃ K C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → 16 / 141 + a1 / C - K / C ^ 2 ≤ rc M C ∧ rc M C ≤ 16 / 141 + K / C := by
  obtain ⟨K, C₀, hK, hC₀, h⟩ := lower_d.{0} (M := M) (by linarith)
  refine ⟨max K Kd, max C₀ (max (4 * Bw + 1) (Kup / e1 (4 / 141) + 1)), fun C hC => ?_⟩
  have c1 : C₀ ≤ C := (le_max_left _ _).trans hC
  have c2 : 4 * Bw + 1 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  have c3 : Kup / e1 (4 / 141) + 1 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans hC
  have hC1 : 1 ≤ C := hC₀.trans c1
  have hC0 : 0 < C := by linarith
  have up : ∀ r ∈ {r | Einf M r C < 0}, r ≤ 16 / 141 + K / C := by
    intro r hr
    by_contra h'
    push Not at h'
    refine absurd (show Einf M r C < 0 from hr) (not_lt.2 (le_sInf ?_))
    rintro e ⟨Ω, _, _, _, P, _, _, φ, hφ, hb, rfl⟩
    refine le_trans ?_ (h Ω P φ hφ hb C c1 r)
    rw [← EReal.coe_zero]
    exact EReal.coe_le_coe_iff.2 (mul_nonneg (by linarith) (integral_nonneg fun ω => sq_nonneg _))
  have lo : ∀ r, r < 16 / 141 + a1 / C - Kd / C ^ 2 → r ∈ {r | Einf M r C < 0} := fun r hr =>
    (sInf_le (tri_mem hM c2 r)).trans_lt (tri_neg hC1 (by linarith) hr)
  constructor
  · have h1 : 16 / 141 + a1 / C - Kd / C ^ 2 ≤ rc M C := le_of_forall_lt fun r hr => by
      obtain ⟨r', hr1, hr2⟩ := exists_between hr
      exact hr1.trans_le (le_csSup ⟨16 / 141 + K / C, up⟩ (lo r' hr2))
    have h2 : Kd / C ^ 2 ≤ max K Kd / C ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · have h1 : rc M C ≤ 16 / 141 + K / C := csSup_le ⟨16 / 141 + a1 / C - Kd / C ^ 2 - 1, lo _ (by linarith)⟩ up
    have h2 : K / C ≤ max K Kd / C := div_le_div_of_nonneg_right (le_max_left _ _) hC0.le
    linarith

/-- **Theorem 1.2 (d)**, above the transition: for `r > 16/141 + K_M/C` the only minimizer among the fields with `|φ| ≤ M` is `0`. -/
theorem theorem_1_2_d_above {M : ℝ} (hM : 0 ≤ M) : ∃ K C₀ : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ), AEStronglyMeasurable φ P → (∀ᵐ ω ∂P, |φ ω| ≤ M) →
      ∀ C : ℝ, C₀ ≤ C → ∀ r : ℝ, 16 / 141 + K / C < r → 0 ≤ energyC P r C φ ∧ (energyC P r C φ ≤ 0 → φ =ᵐ[P] 0) := by
  obtain ⟨K, C₀, hK, hC₀, h⟩ := lower_d.{u} hM
  refine ⟨K, C₀, fun Ω _ _ _ P _ _ φ hφ hb C hC r hr => ?_⟩
  have h1 := h Ω P φ hφ hb C hC r
  have h2 : 0 ≤ ∫ ω, φ ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h3 : 0 < r - 16 / 141 - K / C := by linarith
  refine ⟨le_trans ?_ h1, fun h4 => ?_⟩
  · rw [← EReal.coe_zero]; exact EReal.coe_le_coe_iff.2 (mul_nonneg h3.le h2)
  · have h5 := h1.trans h4
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h5
    have h6 : ∫ ω, φ ω ^ 2 ∂P = 0 := le_antisymm (by by_contra h7; push Not at h7; exact absurd h5 (not_le.2 (mul_pos h3 h7))) h2
    have h7 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) (int2 (MemLp.of_bound hφ M hb))).1 h6
    exact h7.mono fun ω hω => by simpa using hω

/-- **Theorem 1.2 (d)**, the transition is of first order: for `r ≤ 16/141 + a₁/(2C)` the mean square of near minimizers stays
above a positive constant. (The paper states this for `r ≥ 16/141 - 1/1000`; this restriction is not needed.) -/
theorem theorem_1_2_d_jump {M : ℝ} (hM : 1 ≤ M) : ∃ c C₀ : ℝ, 0 < c ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ), AEStronglyMeasurable φ P → (∀ᵐ ω ∂P, |φ ω| ≤ M) →
      ∀ C : ℝ, C₀ ≤ C → ∀ r : ℝ, r ≤ 16 / 141 + a1 / (2 * C) → energyC P r C φ ≤ Einf M r C + ((e1 (4 / 141) / (10 * C) : ℝ) : EReal) → c ≤ ∫ ω, φ ω ^ 2 ∂P := by
  obtain ⟨K, C₀, hK, hC₀, h⟩ := lower_d.{u} (M := M) (by linarith)
  have he := e1_pos (t := 4 / 141) (by norm_num)
  have ha := a1_pos
  have hKu := Kup_nonneg
  set e := e1 (4 / 141) with hedef
  refine ⟨min (24 * (4 / 141) ^ 2) (e * (3 / 10) / K), max C₀ (max (4 * Bw + 1) (10 * (Kup + a1 * Bw ^ 2) / e)), lt_min (by norm_num) (by positivity),
    fun Ω _ _ _ P _ _ φ hφ hb C hC r hr hE => ?_⟩
  have c1 : C₀ ≤ C := (le_max_left _ _).trans hC
  have c2 : 4 * Bw + 1 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  have c3 : 10 * (Kup + a1 * Bw ^ 2) / e ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans hC
  have hC1 : 1 ≤ C := hC₀.trans c1
  have hC0 : 0 < C := by linarith
  rw [div_le_iff₀ he] at c3
  have h1 := h Ω P φ hφ hb C c1 r
  have h2 : energyC P r C φ ≤ ((-e / C + Kup / C ^ 2 + (r - 16 / 141) * ∫ l, triF (4 / 141) (1 / C) l ^ 2 ∂(haar (gens 1)) + e / (10 * C) : ℝ) : EReal) := by
    rw [EReal.coe_add _ (e / (10 * C))]
    exact hE.trans (add_le_add_left ((sInf_le (tri_mem hM c2 r)).trans (tri_energy hC1 r)) _)
  have h3 := EReal.coe_le_coe_iff.1 (h1.trans h2)
  obtain ⟨m1, m2⟩ := tri_m2 (1 / C)
  set m := ∫ l, triF (4 / 141) (1 / C) l ^ 2 ∂(haar (gens 1))
  set x := ∫ ω, φ ω ^ 2 ∂P with hx
  have hx0 : 0 ≤ x := integral_nonneg fun ω => sq_nonneg _
  set δ := 16 / 141 - r with hδ
  have e0 : r - 16 / 141 = -δ := by rw [hδ]; ring
  rw [e0] at h3
  have k1 : (Kup + a1 * Bw ^ 2) / C ^ 2 ≤ e / (10 * C) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right c3 hC0.le]
  have k2 : (Kup + a1 * Bw ^ 2) / C ^ 2 = Kup / C ^ 2 + a1 * Bw ^ 2 / C ^ 2 := by ring
  have k3 : 0 ≤ a1 * Bw ^ 2 / C ^ 2 := by positivity
  have k4 : e / (10 * C) = e / C * (1 / 10) := by field_simp
  have k5 : -e / C = -(e / C) := by ring
  have k6 : 0 < e / C := by positivity
  rw [k4] at h3 k1
  rw [k5] at h3
  rcases le_total 0 δ with hd | hd
  · -- below the transition
    have h4 : δ * (24 * (4 / 141) ^ 2) ≤ δ * m := mul_le_mul_of_nonneg_left m1 hd
    have h5 : δ * (24 * (4 / 141) ^ 2) + e / C * (3 / 10) ≤ (δ + K / C) * x := by nlinarith
    set c := min (24 * (4 / 141) ^ 2) (e * (3 / 10) / K) with hc
    have h6 : (δ + K / C) * c ≤ δ * (24 * (4 / 141) ^ 2) + e / C * (3 / 10) := by
      have g1 : δ * c ≤ δ * (24 * (4 / 141) ^ 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) hd
      have g2 : K / C * c ≤ K / C * (e * (3 / 10) / K) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have g3 : K / C * (e * (3 / 10) / K) = e / C * (3 / 10) := by field_simp
      rw [add_mul]; linarith
    exact le_of_mul_le_mul_left (h6.trans h5) (by positivity)
  · have h4 : -δ * m ≤ a1 / (2 * C) * (24 * (4 / 141) ^ 2 + (1 / C) ^ 2 * Bw ^ 2) := by
      refine mul_le_mul (by rw [hδ]; linarith) m2 (le_trans (by norm_num) m1) (by positivity)
    have h5 : a1 / (2 * C) * (24 * (4 / 141) ^ 2 + (1 / C) ^ 2 * Bw ^ 2) ≤ e / C * (1 / 2) + a1 * Bw ^ 2 / C ^ 2 := by
      have g1 : a1 / (2 * C) * (24 * (4 / 141) ^ 2) = e / C * (1 / 2) := by rw [hedef, e1_a1]; field_simp
      have g2 : a1 / (2 * C) * ((1 / C) ^ 2 * Bw ^ 2) ≤ a1 * ((1 / C) ^ 2 * Bw ^ 2) := by
        refine mul_le_mul_of_nonneg_right (div_le_self ha.le (by linarith)) (by positivity)
      have g3 : a1 * ((1 / C) ^ 2 * Bw ^ 2) = a1 * Bw ^ 2 / C ^ 2 := by field_simp
      rw [mul_add]; linarith
    have h6 : 0 ≤ -δ * x := mul_nonneg (by linarith) hx0
    have h7 : e / C * (3 / 10) ≤ K / C * x := by nlinarith
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ hK]
    have := mul_le_mul_of_nonneg_left h7 hC0.le
    have g1 : C * (e / C * (3 / 10)) = e * (3 / 10) := by field_simp
    have g2 : C * (K / C * x) = x * K := by field_simp
    linarith
end Dodecagonal
