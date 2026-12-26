import Dodecagonal.Exist
import Dodecagonal.Periodic

/-! # Corollary 1.3: the Lifshitz–Petrich free energy in the original parameters; periodic functions as fields -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal InnerProductSpace

section lp
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω]

/-- the Lifshitz–Petrich free energy `F[ψ] = ⟨c/2 (Lψ)² - ε/2 ψ² - α/3 ψ³ + ψ⁴/4⟩` -/
noncomputable def energyLP (P : Measure Ω) (c ε α : ℝ) (f : Ω → ℝ) : EReal :=
  ((ENNReal.ofReal (c / 2) * elast P f : ℝ≥0∞) : EReal)
    + ((∫ ω, (-(ε / 2) * f ω ^ 2 - α / 3 * f ω ^ 3 + 1 / 4 * f ω ^ 4) ∂P : ℝ) : EReal)

variable [MeasurableVAdd₂ ℂ Ω] {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

lemma elast_smul (hf : MemLp f 4 P) (s : ℝ) : elast P (fun ω => s * f ω) = ENNReal.ofReal (s ^ 2) * elast P f := by
  have h1 : IsSpectral P (fun ω => s * f ω) (ENNReal.ofReal (s ^ 2) • specF (toL4 hf)) := by
    have := (isSpectral_specF hf).finite
    refine ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top, fun x => ?_⟩
    rw [charFun_apply, integral_smul_measure, ← charFun_apply, (isSpectral_specF hf).corr, ENNReal.toReal_ofReal (sq_nonneg _),
      real_smul, ← ofReal_mul, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  rw [elast, h1.spm_eq, lintegral_smul_measure, elast, spm_eq hf]; rfl

/-- the rescaling `ψ = (4α/3) φ` -/
theorem energyLP_scale (hf : MemLp f 4 P) {c α : ℝ} (ε : ℝ) (hc : 0 < c) (hα : α ≠ 0) :
    energyLP P c ε α (fun ω => 4 * α / 3 * f ω)
      = ((64 * α ^ 4 / 81 : ℝ) : EReal) * energyC P (-(9 * ε) / (8 * α ^ 2)) (9 * c / (8 * α ^ 2)) f := by
  have h2 : 0 < α ^ 2 := by positivity
  have h4 : 0 < α ^ 4 := by positivity
  rw [energyLP, energyC, elast_smul hf, EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast (by positivity : (0:ℝ) ≤ 64 * α ^ 4 / 81)) (EReal.coe_ne_top _)]
  congr 1
  · have e : ((64 * α ^ 4 / 81 : ℝ) : EReal) = ((ENNReal.ofReal (64 * α ^ 4 / 81) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    rw [e, ← EReal.coe_ennreal_mul, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 3
    field_simp; ring
  · rw [← EReal.coe_mul, energyF, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only; field_simp; ring

/-- `f` is a ground state of the Lifshitz–Petrich free energy: no stationary field has lower energy. (By `law_of`
it is enough to compare with fields on path space.) -/
def IsGroundStateLP (P : Measure Ω) (c ε α : ℝ) (f : Ω → ℝ) : Prop :=
  ∀ μ : ProbabilityMeasure Path, Law μ → energyLP P c ε α f ≤ energyLP (μ : Measure Path) c ε α Path.f₀

lemma Law.scale {μ : ProbabilityMeasure Path} (h : Law μ) (s : ℝ) (hs : s ≠ 0) (c ε α : ℝ) : ∃ ν : ProbabilityMeasure Path, Law ν ∧
    energyLP (ν : Measure Path) c ε α Path.f₀ = energyLP (μ : Measure Path) c ε α (fun g => s * Path.f₀ g) := by
  have := h.inv
  let Φ : Path → Path := fun g => Path.mk (fun x => s * g x) (continuous_const.mul (map_continuous g))
  have hΦ : Measurable Φ := by
    refine Path.measurable_iff.2 fun x => ?_
    exact measurable_const.mul (Path.continuous_eval x).measurable
  have he : ∀ (x : ℂ) (g : Path), Φ (x +ᵥ g) = x +ᵥ Φ g := fun x g => Path.ext fun y => rfl
  have hm := Path.f₀_continuous.measurable
  have h3 : ∀ᵐ g ∂(μ : Measure Path), s * Path.f₀ g = Path.f₀ (Φ g) := Eventually.of_forall fun g => rfl
  have i1 := map_prob (P := (μ : Measure Path)) hΦ
  have i2 := map_inv (P := (μ : Measure Path)) hΦ he
  have hf : MemLp (fun g => s * Path.f₀ g) 4 (μ : Measure Path) := h.mem.const_mul s
  refine ⟨⟨(μ : Measure Path).map Φ, i1⟩, ⟨i2, map_memLp hΦ hm h3 hf⟩, ?_⟩
  have e1 : spm ((μ : Measure Path).map Φ) Path.f₀ = spm (μ : Measure Path) (fun g => s * Path.f₀ g) :=
    ((map_spectral hΦ he hm h3).2 (by rw [spm_eq hf]; exact isSpectral_specF hf)).spm_eq
  simp only [ProbabilityMeasure.coe_mk]
  rw [energyLP, energyLP, elast, elast, e1,
    map_integral hΦ hm h3 (g := fun v => -(ε / 2) * v ^ 2 - α / 3 * v ^ 3 + 1 / 4 * v ^ 4) (by fun_prop)]

/-- A ground state has at most the energy of every stationary field, on whatever probability space. -/
theorem IsGroundStateLP.le {c ε α : ℝ} (hc : 0 < c) (hα : α ≠ 0) (h : IsGroundStateLP P c ε α f) {Ω' : Type*} [MeasurableSpace Ω']
    [AddAction ℂ Ω'] [MeasurableVAdd₂ ℂ Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] [VAddInvariantMeasure ℂ Ω' P'] {f' : Ω' → ℝ}
    (hf' : MemLp f' 4 P') : energyLP P c ε α f ≤ energyLP P' c ε α f' := by
  have hs : 4 * α / 3 ≠ 0 := by positivity
  let g : Ω' → ℝ := fun ω => (4 * α / 3)⁻¹ * f' ω
  have hgf : (fun ω => 4 * α / 3 * g ω) = f' := funext fun ω => by simp only [g]; rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hgL : MemLp g 4 P' := hf'.const_mul _
  by_cases he : elast P' f' = ∞
  · rw [energyLP, energyLP, he, ENNReal.mul_top (by simpa using hc), EReal.coe_ennreal_top, EReal.top_add_coe]; exact le_top
  · have hge : elast P' g ≠ ∞ := by
      rw [elast_smul hf']; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top he
    obtain ⟨-, -, μ, -, h2, h3, -⟩ := law_of hgL hge
    have := h2.inv
    obtain ⟨ν, hν, e⟩ := h2.scale (4 * α / 3) hs c ε α
    refine (h ν hν).trans (le_of_eq ?_)
    rw [e, energyLP_scale h2.mem ε hc hα, h3, ← energyLP_scale hgL ε hc hα, hgf]

/-- ground states of `F` are, after rescaling, ground states of `E_{r,C}` -/
lemma groundState_scale (hf : MemLp f 4 P) {c ε α : ℝ} (hc : 0 < c) (hα : α ≠ 0) (h : IsGroundStateLP P c ε α (fun ω => 4 * α / 3 * f ω)) :
    energyC P (-(9 * ε) / (8 * α ^ 2)) (9 * c / (8 * α ^ 2)) f ≤ Emin (-(9 * ε) / (8 * α ^ 2)) (9 * c / (8 * α ^ 2)) := by
  refine le_iInf₂ fun μ hμ => ?_
  have := hμ.inv
  obtain ⟨ν, hν, e⟩ := hμ.scale (4 * α / 3) (by positivity) c ε α
  have h1 := h ν hν
  rw [e, energyLP_scale hf ε hc hα, energyLP_scale hμ.mem ε hc hα] at h1
  have hp : (0:ℝ) < 64 * α ^ 4 / 81 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 (a := (((64 * α ^ 4 / 81)⁻¹ : ℝ) : EReal)) (by exact_mod_cast (inv_pos.2 hp).le)
  rw [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hp.ne', EReal.coe_one, one_mul, one_mul] at h2
  exact h2

end lp

lemma pow_pos_of_neg {x : ℝ} (h : x < 0) : 0 < x ^ 2 := by nlinarith

lemma r_range {μ : ℝ} (h1 : -(128 / 1269) < μ) (h2 : μ ≤ -(80 / 1269)) :
    4 / 141 < tOf (-(9 * μ) / 8) ∧ tOf (-(9 * μ) / 8) ≤ 5 / 141 ∧ rOf (tOf (-(9 * μ) / 8)) = -(9 * μ) / 8 :=
  ⟨(tOf_mem (by linarith) (by linarith)).1, (tOf_mem (by linarith) (by linarith)).2, rOf_tOf (by linarith)⟩

/-- **Corollary 1.3, first part.** For fixed `c > 0` and `ε = μ α²` with `-128/1269 < μ ≤ -80/1269` there is `κ₀ > 0` such that
for all small `α ≠ 0` no periodic field with periods at most `κ₀ |α|^{-1/5}` is a ground state of `F`. -/
theorem corollary_1_3_periodic {c μ : ℝ} (hc : 0 < c) (h1 : -(128 / 1269) < μ) (h2 : μ ≤ -(80 / 1269)) :
    ∃ κ₀ > 0, ∃ α₀ > 0, ∀ α : ℝ, α ≠ 0 → |α| < α₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] [ErgodicVAdd ℂ Ω P] (f : Ω → ℝ), MemLp f 4 P →
      ∀ p₁ p₂ : ℂ, crs p₁ p₂ ≠ 0 → HasPeriod P f p₁ → HasPeriod P f p₂ → ‖p₁‖ ≤ κ₀ * |α| ^ (-(1 / 5) : ℝ) →
      ‖p₂‖ ≤ κ₀ * |α| ^ (-(1 / 5) : ℝ) → ¬ IsGroundStateLP P c (μ * α ^ 2) α f := by
  obtain ⟨ht, ht', hr⟩ := r_range h1 h2
  set t := tOf (-(9 * μ) / 8) with htd
  have he := eOf_neg ht
  -- the constant
  set A : ℝ := 9 * c * eOf t ^ 2 / (8 * 10 ^ 14) with hA
  have hA0 : 0 < A := by have : 0 < eOf t ^ 2 := pow_pos_of_neg he
                         positivity
  set κ : ℝ := min 1 A with hκ
  have hκ0 : 0 < κ := lt_min one_pos hA0
  have hκ1 : κ ≤ 1 := min_le_left _ _
  refine ⟨κ, hκ0, κ ^ 5, by positivity, fun α hα hαs {Ω} _ _ _ P _ _ _ f hf p₁ p₂ hp hp₁ hp₂ hl₁ hl₂ hg => ?_⟩
  have ha : 0 < |α| := abs_pos.2 hα
  set ℓ := κ * |α| ^ (-(1 / 5) : ℝ) with hℓ
  have hpow : (|α| ^ (-(1 / 5) : ℝ)) ^ 5 = |α|⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num; exact Real.rpow_neg_one _
  have hx0 : 0 < |α| ^ (-(1 / 5) : ℝ) := Real.rpow_pos_of_pos ha _
  have hℓ0 : 0 < ℓ := by positivity
  have hℓ5 : ℓ ^ 5 = κ ^ 5 * |α|⁻¹ := by rw [hℓ, mul_pow, hpow]
  have hℓ1 : 1 ≤ ℓ := by
    by_contra h
    push Not at h
    have h3 : ℓ ^ 5 < 1 := pow_lt_one₀ hℓ0.le h (by norm_num)
    rw [hℓ5, ← div_eq_mul_inv, div_lt_one ha] at h3
    linarith
  -- rescale
  have hs : 4 * α / 3 ≠ 0 := by positivity
  let g : Ω → ℝ := fun ω => (4 * α / 3)⁻¹ * f ω
  have hgf : (fun ω => 4 * α / 3 * g ω) = f := funext fun ω => by simp only [g]; rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hgL : MemLp g 4 P := hf.const_mul _
  have hE := groundState_scale hgL (c := c) (ε := μ * α ^ 2) hc hα (by rw [hgf]; exact hg)
  have e1 : -(9 * (μ * α ^ 2)) / (8 * α ^ 2) = rOf t := by rw [hr]; field_simp
  have hC0 : 0 < 9 * c / (8 * α ^ 2) := by positivity
  rw [e1] at hE
  have h3 := hE.trans (Emin_le_eOf t hC0)
  refine absurd h3 (not_le.2 (theorem_1_2_a hgL hp ?_ ?_ hℓ1 hl₁ hl₂ ht ht' ?_))
  · exact hp₁.mono fun ω h => by simp only [g]; rw [h]
  · exact hp₂.mono fun ω h => by simp only [g]; rw [h]
  · have h4 : ℓ ^ 10 = κ ^ 10 * (α ^ 2)⁻¹ := by
      calc ℓ ^ 10 = (ℓ ^ 5) ^ 2 := by ring
        _ = κ ^ 10 * (|α| ^ 2)⁻¹ := by rw [hℓ5]; ring
        _ = _ := by rw [sq_abs]
    have h5 : κ ^ 10 ≤ A := (pow_le_of_le_one hκ0.le hκ1 (by norm_num)).trans (min_le_right _ _)
    have h6 : 0 < eOf t ^ 2 := pow_pos_of_neg he
    have h7 : 0 < α ^ 2 := by positivity
    rw [h4, div_le_iff₀ h6]
    calc 10 ^ 14 * (κ ^ 10 * (α ^ 2)⁻¹) ≤ 10 ^ 14 * (A * (α ^ 2)⁻¹) := by gcongr
      _ = _ := by rw [hA]; field_simp

/-- **Corollary 1.3, second part.** As `α → 0` the ground states of `F`, divided by `4α/3`, approach the dodecagonal
quasicrystals of amplitude `t(-9μ/8)` in the sense of Theorem 1.2 (b). -/
theorem corollary_1_3_limit {c μ : ℝ} (hc : 0 < c) (h1 : -(128 / 1269) < μ) (h2 : μ ≤ -(80 / 1269)) (R : ℝ) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ α₀ > 0, ∀ α : ℝ, α ≠ 0 → |α| < α₀ → ∀ {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (f : Ω → ℝ), MemLp f 4 P →
      IsGroundStateLP P c (μ * α ^ 2) α f →
      P {ω | Far (tOf (-(9 * μ) / 8)) R η fun x => (4 * α / 3)⁻¹ * f (x +ᵥ ω)} ≤ ENNReal.ofReal ε := by
  obtain ⟨ht, ht', hr⟩ := r_range h1 h2
  obtain ⟨C₀, hC₀, δ, hδ, h⟩ := theorem_1_2_b ht ht' R hη hε
  refine ⟨√(9 * c / (8 * C₀)), Real.sqrt_pos.2 (by positivity), fun α hα hαs {Ω} _ _ _ P _ _ f hf hg => ?_⟩
  have hs : 4 * α / 3 ≠ 0 := by positivity
  let g : Ω → ℝ := fun ω => (4 * α / 3)⁻¹ * f ω
  have hgf : (fun ω => 4 * α / 3 * g ω) = f := funext fun ω => by simp only [g]; rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hgL : MemLp g 4 P := hf.const_mul _
  have hE := groundState_scale hgL (c := c) (ε := μ * α ^ 2) hc hα (by rw [hgf]; exact hg)
  have e1 : -(9 * (μ * α ^ 2)) / (8 * α ^ 2) = rOf (tOf (-(9 * μ) / 8)) := by rw [hr]; field_simp
  rw [e1] at hE
  have hC : 9 * c / (8 * α ^ 2) ≥ C₀ := by
    have h3 := (Real.lt_sqrt (abs_nonneg α)).1 hαs
    rw [sq_abs, lt_div_iff₀ (by positivity)] at h3
    rw [ge_iff_le, le_div_iff₀ (by positivity)]
    linarith
  refine h _ hC P g hgL (hE.trans ?_)
  calc _ = Emin (rOf (tOf (-(9 * μ) / 8))) (9 * c / (8 * α ^ 2)) + 0 := (add_zero _).symm
    _ ≤ _ := by gcongr; exact_mod_cast hδ.le

/-! ### Periodic functions as stationary fields -/

section periodic
open Flow

/-- the representative in `[0,1)` -/
noncomputable def rep01 (c : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 c : ℝ)

lemma coe_rep01 (c : UnitAddCircle) : ((rep01 c : ℝ) : UnitAddCircle) = c := AddCircle.coe_equivIco

lemma rep01_add (s : ℝ) (c : UnitAddCircle) : ∃ n : ℤ, rep01 ((s : UnitAddCircle) + c) = s + rep01 c + n := by
  have h : ((rep01 ((s : UnitAddCircle) + c) : ℝ) : UnitAddCircle) = ((s + rep01 c : ℝ) : UnitAddCircle) := by
    rw [coe_rep01, AddCircle.coe_add, coe_rep01]
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_iff_sub_mem).1 h)
  refine ⟨n, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  linarith

/-- `2π` times the dual basis of the period lattice -/
noncomputable def dualB (p₁ p₂ : ℂ) : Fin 2 → ℂ :=
  ![⟨2 * Real.pi * p₂.im / crs p₁ p₂, -(2 * Real.pi * p₂.re / crs p₁ p₂)⟩, ⟨-(2 * Real.pi * p₁.im / crs p₁ p₂), 2 * Real.pi * p₁.re / crs p₁ p₂⟩]

/-- the periodic function `ψ` with a uniformly distributed translation, a field on the torus `ℝ²/(ℤp₁ + ℤp₂)` -/
noncomputable def perField (ψ : ℂ → ℝ) (p₁ p₂ : ℂ) (l : Flow (dualB p₁ p₂)) : ℝ := ψ (rep01 (l 0) * p₁ + rep01 (l 1) * p₂)

lemma inner_re (a b : ℂ) : ⟪a, b⟫_ℝ = a.re * b.re + a.im * b.im := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

lemma periodic_int {ψ : ℂ → ℝ} {p : ℂ} (h : ∀ x, ψ (x + p) = ψ x) (n : ℤ) (x : ℂ) : ψ (x + n * p) = ψ x := by
  have : Function.Periodic ψ p := h
  have h2 := this.int_mul n x
  exact h2

/-- The sample functions of `perField ψ` are the translates of `ψ`. -/
lemma perField_vadd {ψ : ℂ → ℝ} {p₁ p₂ : ℂ} (hp : crs p₁ p₂ ≠ 0) (h₁ : ∀ x, ψ (x + p₁) = ψ x) (h₂ : ∀ x, ψ (x + p₂) = ψ x)
    (x : ℂ) (l : Flow (dualB p₁ p₂)) : perField ψ p₁ p₂ (x +ᵥ l) = ψ (x + (rep01 (l 0) * p₁ + rep01 (l 1) * p₂)) := by
  have hpi := Real.pi_ne_zero
  set s : Fin 2 → ℝ := fun j => ⟪dualB p₁ p₂ j, x⟫_ℝ / (2 * Real.pi) with hs
  have e0 : (x +ᵥ l) 0 = ((s 0 : ℝ) : UnitAddCircle) + l 0 := rfl
  have e1 : (x +ᵥ l) 1 = ((s 1 : ℝ) : UnitAddCircle) + l 1 := rfl
  obtain ⟨n, hn⟩ := rep01_add (s 0) (l 0)
  obtain ⟨m, hm⟩ := rep01_add (s 1) (l 1)
  have hx : x = s 0 * p₁ + s 1 * p₂ := by
    apply Complex.ext
    · simp only [hs, dualB, inner_re, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      field_simp; rw [crs]; ring
    · simp only [hs, dualB, inner_re, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp; rw [crs]; ring
  rw [perField, e0, e1, hn, hm]
  have e : (((s 0 + rep01 (l 0) + n : ℝ) : ℂ) * p₁ + ((s 1 + rep01 (l 1) + m : ℝ) : ℂ) * p₂)
      = (x + (rep01 (l 0) * p₁ + rep01 (l 1) * p₂)) + n * p₁ + m * p₂ := by
    conv_rhs => rw [hx]
    push_cast; ring
  rw [e, periodic_int h₂, periodic_int h₁]

/-- **Theorem 1.2 (a) for periodic functions.** Let `ψ` be a function with periods `p₁, p₂` of length at most `ℓ`, `L⁴` on the
unit cell. If `C ≥ K ℓ¹⁰/e(r)²`, `K = 10¹⁴`, then `E_{r,C}(ψ) > e(r) ≥ min E_{r,C}`. -/
theorem theorem_1_2_a_periodic {ψ : ℂ → ℝ} {p₁ p₂ : ℂ} (hp : crs p₁ p₂ ≠ 0) (h₁ : ∀ x, ψ (x + p₁) = ψ x)
    (h₂ : ∀ x, ψ (x + p₂) = ψ x) (hψ : MemLp (perField ψ p₁ p₂) 4 (haar (dualB p₁ p₂))) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hl₁ : ‖p₁‖ ≤ ℓ)
    (hl₂ : ‖p₂‖ ≤ ℓ) {t : ℝ} (ht : 4 / 141 < t) (ht' : t ≤ 5 / 141) {C : ℝ} (hC : 10 ^ 14 * ℓ ^ 10 / eOf t ^ 2 ≤ C) :
    (eOf t : EReal) < energyC (haar (dualB p₁ p₂)) (rOf t) C (perField ψ p₁ p₂) ∧ Emin (rOf t) C ≤ (eOf t : ℝ) := by
  have hpi := Real.pi_ne_zero
  have herg : ErgodicVAdd ℂ (Flow (dualB p₁ p₂)) (haar (dualB p₁ p₂)) := by
    refine Flow.ergodic fun n hn => ?_
    have h3 : ∀ p : ℂ, ⟪kv (dualB p₁ p₂) n, p⟫_ℝ = n 0 * ⟪dualB p₁ p₂ 0, p⟫_ℝ + n 1 * ⟪dualB p₁ p₂ 1, p⟫_ℝ := by
      intro p
      simp only [kv, Fin.sum_univ_two, inner_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
      ring
    have h4 := h3 p₁
    have h5 := h3 p₂
    rw [hn, inner_zero_left] at h4 h5
    simp only [inner_re, dualB, Matrix.cons_val_zero, Matrix.cons_val_one] at h4 h5
    have h6 : (n 0 : ℝ) * (2 * Real.pi) = 0 := by
      rw [h4]; field_simp; rw [crs]; ring
    have h7 : (n 1 : ℝ) * (2 * Real.pi) = 0 := by
      rw [h5]; field_simp; rw [crs]; ring
    have h8 : (2 * Real.pi) ≠ 0 := by positivity
    funext j
    fin_cases j
    · exact_mod_cast (mul_eq_zero.1 h6).resolve_right h8
    · exact_mod_cast (mul_eq_zero.1 h7).resolve_right h8
  have hper : ∀ p, (∀ x, ψ (x + p) = ψ x) → HasPeriod (haar (dualB p₁ p₂)) (perField ψ p₁ p₂) p := fun p h =>
    Eventually.of_forall fun l => by rw [perField_vadd hp h₁ h₂, add_comm, h]; rfl
  refine ⟨theorem_1_2_a hψ hp (hper _ h₁) (hper _ h₂) hℓ hl₁ hl₂ ht ht' hC, Emin_le_eOf t (lt_of_lt_of_le ?_ hC)⟩
  have : 0 < eOf t ^ 2 := pow_pos_of_neg (eOf_neg ht)
  positivity

end periodic
end Dodecagonal
