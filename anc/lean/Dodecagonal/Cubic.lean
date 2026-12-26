import Dodecagonal.VdcField

/-! # The cubic correlation of Helmholtz fields is carried by the atoms -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

namespace Rep
open scoped ContDiff

lemma conj_chr (k y : ℂ) : (starRingEnd ℂ) (chr k y) = cexp ((⟪k, y⟫_ℝ : ℂ) * I) := by
  rw [← chr_neg_left, chr, inner_neg_left]; congr 1; push_cast; ring

lemma conj_chr_line (k v : ℂ) (t : ℝ) :
    (starRingEnd ℂ) (chr k (t • v)) = cexp ((t : ℂ) * ((⟪k, v⟫_ℝ : ℂ) * I)) := by
  rw [conj_chr, inner_smul_right]; congr 1; push_cast; ring

lemma hasDerivAt_conj_chr (k v : ℂ) :
    HasDerivAt (fun t : ℝ => (starRingEnd ℂ) (chr k (t • v))) ((⟪k, v⟫_ℝ : ℂ) * I) 0 := by
  simp only [conj_chr_line]
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * ((⟪k, v⟫_ℝ : ℂ) * I)) (1 * ((⟪k, v⟫_ℝ : ℂ) * I)) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const _
  have h2 := h1.cexp
  simpa using h2

section hilbert
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {R : Rep X}

/-- eigenvectors diagonalize derivatives -/
lemma inner_eig_D {k : ℂ} {e b : X} (he : e ∈ R.eig k) (hb : R.Smooth b) (v : ℂ) :
    ⟪e, R.D v b⟫_ℂ = (⟪k, v⟫_ℝ : ℂ) * I * ⟪e, b⟫_ℂ := by
  have h1 : HasDerivAt (fun t : ℝ => ⟪e, R.U (t • v) b⟫_ℂ) (⟪e, R.D v b⟫_ℂ) 0 := by
    have h := hb.hasDerivAt v 0
    rw [zero_smul, R.zero'] at h
    have := ((innerSL ℂ e).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
    exact this
  have h2 := (hasDerivAt_conj_chr k v).mul_const ⟪e, b⟫_ℂ
  have h3 : (fun t : ℝ => ⟪e, R.U (t • v) b⟫_ℂ)
      = fun t : ℝ => (starRingEnd ℂ) (chr k (t • v)) * ⟪e, b⟫_ℂ := by
    funext t
    have h5 : R.U (t • v) e = (starRingEnd ℂ) (chr k (t • v)) • e := he _
    have h2 : e = chr k (t • v) • R.U (t • v) e := by rw [h5, smul_smul, chr_mul_conj, one_smul]
    conv_lhs => rw [h2, inner_smul_left, LinearIsometry.inner_map_map]
  rw [h3] at h1
  exact h1.unique h2

lemma helm_inner_eig {ρ : ℝ} {k : ℂ} {e b : X} (he : e ∈ R.eig k) (hb : R.Helm ρ b)
    (hk : ‖k‖ ^ 2 ≠ ρ ^ 2) : ⟪e, b⟫_ℂ = 0 := by
  have h := congrArg (fun x => ⟪e, x⟫_ℂ) hb.eq
  simp only [inner_add_right, inner_smul_right] at h
  rw [inner_eig_D he (hb.smooth.D 1), inner_eig_D he hb.smooth, inner_eig_D he (hb.smooth.D I),
    inner_eig_D he hb.smooth] at h
  have e1 : ⟪k, (1:ℂ)⟫_ℝ = k.re := by simp [Complex.inner]
  have e2 : ⟪k, I⟫_ℝ = k.im := by simp [Complex.inner]
  rw [e1, e2] at h
  have e3 : ((‖k‖ ^ 2 - ρ ^ 2 : ℝ) : ℂ) * ⟪e, b⟫_ℂ = 0 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    push_cast
    linear_combination (-1 : ℂ) * h + ((k.re : ℂ) ^ 2 + (k.im : ℂ) ^ 2) * ⟪e, b⟫_ℂ * I_sq
  rcases mul_eq_zero.1 e3 with h1 | h1
  · exact absurd (sub_eq_zero.1 (by exact_mod_cast h1)) hk
  · exact h1

lemma helm_atom [CompleteSpace X] {ρ : ℝ} {k : ℂ} {b : X} (hb : R.Helm ρ b)
    (hk : ‖k‖ ^ 2 ≠ ρ ^ 2) : R.atom k b = 0 :=
  R.atom_eq_of (R.eig k).zero_mem fun e he => by rw [helm_inner_eig he hb hk, inner_zero_right]

end hilbert

section banach
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {R : Rep X}

lemma eig_smooth {k : ℂ} {e : X} (he : e ∈ R.eig k) : R.Smooth e := by
  have h1 : ContDiff ℝ ∞ fun y : ℂ => cexp ((⟪k, y⟫_ℝ : ℂ) * I) • e := by
    refine ContDiff.smul (ContDiff.cexp (ContDiff.mul ?_ contDiff_const)) contDiff_const
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id)
  have h2 : (fun y : ℂ => R.U y e) = fun y : ℂ => cexp ((⟪k, y⟫_ℝ : ℂ) * I) • e := by
    funext y; rw [← conj_chr]; exact he y
  rw [Smooth, h2]; exact h1

lemma eig_D {k : ℂ} {e : X} (he : e ∈ R.eig k) (v : ℂ) : R.D v e = ((⟪k, v⟫_ℝ : ℂ) * I) • e := by
  have h := (eig_smooth he).hasDerivAt v 0
  rw [zero_smul, R.zero'] at h
  have h2 := (hasDerivAt_conj_chr k v).smul_const e
  have h3 : (fun t : ℝ => R.U (t • v) e) = fun t : ℝ => (starRingEnd ℂ) (chr k (t • v)) • e :=
    funext fun t => he _
  rw [h3] at h
  exact h.unique h2

lemma eig_helm {k : ℂ} {e : X} (he : e ∈ R.eig k) : R.Helm ‖k‖ e := by
  refine ⟨eig_smooth he, ?_⟩
  rw [eig_D he, eig_D he, (eig_smooth he).D_smul, (eig_smooth he).D_smul, eig_D he, eig_D he,
    smul_smul, smul_smul, ← add_smul]
  congr 1
  have e1 : ⟪k, (1:ℂ)⟫_ℝ = k.re := by simp [Complex.inner]
  have e2 : ⟪k, I⟫_ℝ = k.im := by simp [Complex.inner]
  have e3 : (‖k‖ : ℂ) ^ 2 = (k.re : ℂ) ^ 2 + (k.im : ℂ) ^ 2 := by
    rw [← ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; push_cast; ring
  rw [e1, e2, e3]
  linear_combination ((k.re : ℂ) ^ 2 + (k.im : ℂ) ^ 2) * I_sq

lemma Smooth.zero : R.Smooth (0 : X) := by
  have : (fun y : ℂ => R.U y (0 : X)) = fun _ => 0 := funext fun y => map_zero _
  rw [Smooth, this]; exact contDiff_const

lemma D_zero (v : ℂ) : R.D v (0 : X) = 0 := by
  have := (Smooth.zero (R := R)).D_smul 0 v
  rwa [zero_smul, zero_smul] at this

lemma Helm.zero {ρ : ℝ} : R.Helm ρ (0 : X) := ⟨Smooth.zero, by simp [D_zero]⟩

lemma Helm.add {ρ : ℝ} {b c : X} (hb : R.Helm ρ b) (hc : R.Helm ρ c) : R.Helm ρ (b + c) := by
  refine ⟨hb.smooth.add hc.smooth, ?_⟩
  rw [hb.smooth.D_add hc.smooth, hb.smooth.D_add hc.smooth, (hb.smooth.D 1).D_add (hc.smooth.D 1),
    (hb.smooth.D I).D_add (hc.smooth.D I), smul_add, ← hb.eq, ← hc.eq]
  abel

lemma Helm.smul {ρ : ℝ} {b : X} (hb : R.Helm ρ b) (a : ℂ) : R.Helm ρ (a • b) := by
  refine ⟨hb.smooth.smul a, ?_⟩
  rw [hb.smooth.D_smul, hb.smooth.D_smul, (hb.smooth.D 1).D_smul, (hb.smooth.D I).D_smul, ← smul_add,
    hb.eq, smul_comm]

lemma Helm.sub {ρ : ℝ} {b c : X} (hb : R.Helm ρ b) (hc : R.Helm ρ c) : R.Helm ρ (b - c) := by
  have := hb.add (hc.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

lemma Helm.sum {ρ : ℝ} {ι : Type*} (S : Finset ι) {b : ι → X} (hb : ∀ i ∈ S, R.Helm ρ (b i)) :
    R.Helm ρ (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Helm.zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hb i (Finset.mem_insert_self _ _)).add (ih fun j hj => hb j (Finset.mem_insert_of_mem hj))

end banach
end Rep

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

lemma mul4_comm (b c : Lp ℂ 4 P) : mul4 P b c = mul4 P c b := by
  apply Lp.ext
  filter_upwards [mul4_coe b c, mul4_coe c b] with ω h1 h2
  rw [h1, h2, mul_comm]

/-- moving a factor to the other side -/
lemma inner_incl_mul' (a b c : Lp ℂ 4 P) :
    ⟪incl P a, mul4 P b c⟫_ℂ = ⟪mul4 P a (star c), incl P b⟫_ℂ := by
  rw [mul4_comm, inner_incl_mul]

/-- averages over translations of one factor -/
lemma avg_factor {lam : ℂ} (hl : lam ≠ 0) (a b c : Lp ℂ 4 P) (h0 : (R2 P).atom 0 (incl P b) = 0) :
    Tendsto (fun r : ℝ => ∫ z, ⟪incl P a, mul4 P ((R4 P).U (lam * z) b) c⟫_ℂ ∂(gam r)) atTop (𝓝 0) := by
  have h1 : ∀ r : ℝ, ∫ z, ⟪incl P a, mul4 P ((R4 P).U (lam * z) b) c⟫_ℂ ∂(gam r)
      = ⟪mul4 P a (star c), (R2 P).op (gam (‖lam‖ * r)) (chr 0) (incl P b)⟫_ℂ := by
    intro r
    have hc := (R2 P).cont' (incl P b)
    simp only [inner_incl_mul', ← incl_equiv]
    rw [← gam_map_mul, Rep.op, integral_map (by fun_prop)
      (by simp only [chr_zero_left, one_smul]; exact hc.aestronglyMeasurable), ← integral_inner]
    · simp only [chr_zero_left, one_smul]
    · simp only [chr_zero_left, one_smul]
      exact bdd_integrable (B := ‖incl P b‖) (hc.comp (by fun_prop)) fun z => by
        rw [LinearIsometry.norm_map]
  simp only [h1]
  have h2 : Tendsto (fun M : ℝ => ‖lam‖ * M) atTop atTop :=
    tendsto_id.const_mul_atTop (norm_pos_iff.2 hl)
  have h3 := (tendsto_const_nhds (x := mul4 P a (star c))).inner (𝕜 := ℂ)
    (((R2 P).tendsto_atom 0 (incl P b)).comp h2)
  rwa [h0, inner_zero_right] at h3

lemma factor_integrable (lam : ℂ) (a b c : Lp ℂ 4 P) (r : ℝ) :
    Integrable (fun z => ⟪incl P a, mul4 P ((R4 P).U (lam * z) b) c⟫_ℂ) (gam r) := by
  have h1 : Continuous fun z : ℂ => (R4 P).U (lam * z) b :=
    ((R4 P).cont' b).comp (continuous_const.mul continuous_id)
  refine bdd_integrable (B := ‖incl P a‖ * (‖b‖ * ‖c‖))
    (continuous_const.inner (bilin_continuous (mul4 P) h1 continuous_const)) fun z => ?_
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (mul4_norm_le _ _).trans ?_
  rw [LinearIsometry.norm_map]

lemma integral_four {μ : Measure ℂ} [IsProbabilityMeasure μ] {f g h : ℂ → ℂ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) (C x y w : ℂ) :
    ∫ z, C + (x * f z + (y * g z + w * h z)) ∂μ
      = C + (x * ∫ z, f z ∂μ + (y * ∫ z, g z ∂μ + w * ∫ z, h z ∂μ)) := by
  have i1 := hf.const_mul x
  have i2 := hg.const_mul y
  have i3 := hh.const_mul w
  have e3 : ∫ z, (y * g z + w * h z) ∂μ = ∫ z, y * g z ∂μ + ∫ z, w * h z ∂μ := integral_add i2 i3
  have e2 : ∫ z, (x * f z + (y * g z + w * h z)) ∂μ = ∫ z, x * f z ∂μ + ∫ z, (y * g z + w * h z) ∂μ :=
    integral_add i1 (i2.add i3)
  have e1 : ∫ z, C + (x * f z + (y * g z + w * h z)) ∂μ
      = ∫ _, C ∂μ + ∫ z, (x * f z + (y * g z + w * h z)) ∂μ :=
    integral_add (integrable_const _) (i1.add (i2.add i3))
  rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_const_mul]
  simp

section sheet
variable {ρ₁ ρ₂ ρ₃ κ₀ σ : ℝ} {a b c : Lp ℂ 4 P}

lemma slope_sub (σ : ℝ) : slope ρ₂ ρ₃ κ₀ (-σ) - slope ρ₂ ρ₃ κ₀ σ
    = -(2 * I * (σ * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) : ℝ)) / (ρ₂:ℂ) ^ 2 := by
  unfold slope; push_cast; ring

lemma sigma_ne (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) :
    σ * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) ≠ 0 := by
  intro h
  have : σ * (σ * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2)) = 1 := by linear_combination hσ
  rw [h, mul_zero] at this; exact zero_ne_one this

lemma slope_sub_ne (h2 : ρ₂ ≠ 0) (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) :
    slope ρ₂ ρ₃ κ₀ (-σ) - slope ρ₂ ρ₃ κ₀ σ ≠ 0 := by
  rw [slope_sub]
  have h3 : ((σ * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sigma_ne hσ
  have h2' : (ρ₂ : ℂ) ≠ 0 := by exact_mod_cast h2
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h3))
    (pow_ne_zero 2 h2')

/-- the slopes are not real -/
lemma slope_im (h2 : ρ₂ ≠ 0) (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) :
    (slope ρ₂ ρ₃ κ₀ σ).im ≠ 0 := by
  have : (slope ρ₂ ρ₃ κ₀ σ).im = σ * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) / ρ₂ ^ 2 := by
    rw [slope, ← ofReal_pow, div_ofReal_im]
    simp [-ofReal_mul, -ofReal_pow, -ofReal_sub, Complex.mul_im]
  rw [this]
  exact div_ne_zero (sigma_ne hσ) (pow_ne_zero 2 h2)

lemma atom_zero_helm {ρ : ℝ} (hρ : ρ ≠ 0) {b : Lp ℂ 4 P} (hb : (R4 P).Helm ρ b) :
    (R2 P).atom 0 (incl P b) = 0 :=
  Rep.helm_atom (helm_incl hb) (by rw [norm_zero]; simpa using (pow_ne_zero 2 hρ).symm)

/-- averaging along one family of planes picks out one sheet -/
theorem sheet_limit (ha : (R4 P).Helm ρ₁ a) (hb : (R4 P).Helm ρ₂ b) (hc : (R4 P).Helm ρ₃ c)
    (h2 : ρ₂ ≠ 0) (hκ : κ₀ = (ρ₂ ^ 2 + ρ₃ ^ 2 - ρ₁ ^ 2) / 2)
    (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) :
    Tendsto (fun r : ℝ => ⟪incl P a, avgw (-slope ρ₂ ρ₃ κ₀ σ) b c r⟫_ℂ) atTop
      (𝓝 (1 / 2 * (R4 P).sheet (mul4 P) (incl P a) σ b c)) := by
  set lam := slope ρ₂ ρ₃ κ₀ (-σ) - slope ρ₂ ρ₃ κ₀ σ with hlam
  have hl : lam ≠ 0 := slope_sub_ne h2 hσ
  have key : ∀ z, ⟪incl P a, prodw (-slope ρ₂ ρ₃ κ₀ σ) b c z⟫_ℂ
      = 1 / 2 * (R4 P).sheet (mul4 P) (incl P a) σ b c
        + (1 / 2 * ⟪incl P a, mul4 P ((R4 P).U (lam * z) b) c⟫_ℂ
          + (-(σ:ℂ) / 2 * ⟪incl P a, mul4 P ((R4 P).U (lam * z) ((R4 P).D 1 b)) ((R4 P).D I c)⟫_ℂ
            + (σ:ℂ) / 2 * ⟪incl P a, mul4 P ((R4 P).U (lam * z) ((R4 P).D I b)) ((R4 P).D 1 c)⟫_ℂ)) := by
    intro z
    rw [prodw, neg_mul, Rep.two_sheets (S := R2 P) (R := R4 P) (M := mul4 P) (fun x b c => mul4_equiv x b c)
      (helm_incl ha) hb hc h2 hκ hσ z, ← hlam]
    simp only [Rep.sheet, Rep.ant, hb.smooth.D_U]
    push_cast; ring
  have e : ∀ r : ℝ, ⟪incl P a, avgw (-slope ρ₂ ρ₃ κ₀ σ) b c r⟫_ℂ
      = 1 / 2 * (R4 P).sheet (mul4 P) (incl P a) σ b c
        + (1 / 2 * ∫ z, ⟪incl P a, mul4 P ((R4 P).U (lam * z) b) c⟫_ℂ ∂(gam r)
          + (-(σ:ℂ) / 2 * ∫ z, ⟪incl P a, mul4 P ((R4 P).U (lam * z) ((R4 P).D 1 b)) ((R4 P).D I c)⟫_ℂ ∂(gam r)
            + (σ:ℂ) / 2 * ∫ z, ⟪incl P a, mul4 P ((R4 P).U (lam * z) ((R4 P).D I b)) ((R4 P).D 1 c)⟫_ℂ ∂(gam r))) := by
    intro r
    have i0 := factor_integrable lam a b c r
    have i1 := factor_integrable lam a ((R4 P).D 1 b) ((R4 P).D I c) r
    have i2 := factor_integrable lam a ((R4 P).D I b) ((R4 P).D 1 c) r
    rw [avgw, ← integral_inner (bdd_integrable (prodw_continuous _ b c) (prodw_norm _ b c)),
      funext key, integral_four i0 i1 i2]
  simp only [e]
  have l0 := avg_factor hl a b c (atom_zero_helm h2 hb)
  have l1 := avg_factor hl a ((R4 P).D 1 b) ((R4 P).D I c) (atom_zero_helm h2 (hb.D 1))
  have l2 := avg_factor hl a ((R4 P).D I b) ((R4 P).D 1 c) (atom_zero_helm h2 (hb.D I))
  have := (tendsto_const_nhds (x := 1 / 2 * (R4 P).sheet (mul4 P) (incl P a) σ b c)).add
    ((l0.const_mul (1/2)).add ((l1.const_mul (-(σ:ℂ)/2)).add (l2.const_mul ((σ:ℂ)/2))))
  simpa using this

/-- The correlation is the limit of the two averages. -/
theorem corr_two (ha : (R4 P).Helm ρ₁ a) (hb : (R4 P).Helm ρ₂ b) (hc : (R4 P).Helm ρ₃ c)
    (h2 : ρ₂ ≠ 0) (hκ : κ₀ = (ρ₂ ^ 2 + ρ₃ ^ 2 - ρ₁ ^ 2) / 2)
    (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) :
    Tendsto (fun r : ℝ => ⟪incl P a, avgw (-slope ρ₂ ρ₃ κ₀ σ) b c r⟫_ℂ
      + ⟪incl P a, avgw (-slope ρ₂ ρ₃ κ₀ (-σ)) b c r⟫_ℂ) atTop (𝓝 ⟪incl P a, mul4 P b c⟫_ℂ) := by
  have h1 := sheet_limit ha hb hc h2 hκ hσ
  have h3 := sheet_limit (σ := -σ) ha hb hc h2 hκ (by rw [neg_sq]; exact hσ)
  have h4 := h1.add h3
  have e : (1:ℂ) / 2 * (R4 P).sheet (mul4 P) (incl P a) σ b c
      + 1 / 2 * (R4 P).sheet (mul4 P) (incl P a) (-σ) b c = ⟪incl P a, mul4 P b c⟫_ℂ := by
    simp only [Rep.sheet]; push_cast; ring
  rwa [e] at h4

end sheet

section ergodic
variable [ErgodicVAdd ℂ Ω P] {ρ₁ ρ₂ ρ₃ κ₀ σ : ℝ} {a b c : Lp ℂ 4 P}

/-- If all atoms of `b` are small, the cubic correlation is small. -/
theorem corr_small (ha : (R4 P).Helm ρ₁ a) (hb : (R4 P).Helm ρ₂ b) (hc : (R4 P).Helm ρ₃ c)
    (h2 : ρ₂ ≠ 0) (hκ : κ₀ = (ρ₂ ^ 2 + ρ₃ ^ 2 - ρ₁ ^ 2) / 2)
    (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ k, ‖(R2 P).atom k (incl P b)‖ ≤ δ) :
    ‖⟪incl P a, mul4 P b c⟫_ℂ‖ ≤ 2 * ‖incl P a‖ * ‖incl P c‖ * δ := by
  have hδ' : ∀ k, ((R2 P).spec (incl P b)).real {k} ≤ δ ^ 2 := fun k => by
    rw [← Rep.norm_atom_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hδ k) 2
  have hne : ∀ s : ℝ, s ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1 →
      -slope ρ₂ ρ₃ κ₀ s ≠ 0 ∧ -slope ρ₂ ρ₃ κ₀ s ≠ 1 := by
    intro s hs
    have := slope_im h2 hs
    constructor
    · intro h
      rw [neg_eq_zero] at h; rw [h] at this; simp at this
    · intro h
      have h' : slope ρ₂ ρ₃ κ₀ s = -1 := by linear_combination -h
      rw [h'] at this; simp at this
  have hs' : (-σ) ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1 := by rw [neg_sq]; exact hσ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- choose a square root with small error
  have bound : ∀ s : ℝ, s ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1 → ∀ η : ℝ, 0 < η →
      ∀ᶠ r in atTop, ‖⟪incl P a, avgw (-slope ρ₂ ρ₃ κ₀ s) b c r⟫_ℂ‖
        ≤ ‖incl P a‖ * (δ * ‖incl P c‖ + η) := by
    intro s hs η hη
    filter_upwards [vdc_bound (hne s hs).1 (hne s hs).2 b c hδ' (pow_pos hη 2)] with r hr
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h0 : 0 ≤ δ * ‖incl P c‖ := by positivity
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith
  have hA : 0 < 2 * (‖incl P a‖ + 1) := by positivity
  have h1 := (corr_two ha hb hc h2 hκ hσ).norm
  refine le_of_tendsto h1 ?_
  filter_upwards [bound σ hσ (ε / (2 * (‖incl P a‖ + 1))) (by positivity),
    bound (-σ) hs' (ε / (2 * (‖incl P a‖ + 1))) (by positivity)] with r h3 h4
  refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
  have h5 : 2 * ‖incl P a‖ * (ε / (2 * (‖incl P a‖ + 1))) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hA]; nlinarith [norm_nonneg (incl P a)]
  linarith

end ergodic
end Dodecagonal
