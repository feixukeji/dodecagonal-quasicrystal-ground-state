import Dodecagonal.OneCircle
import Dodecagonal.QCEq
import Dodecagonal.Hex

/-! # Ergodic fields on the unit circle: amplitudes and the lower bound -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

/-- the unit circle -/
def S1 : Set ℂ := {k | ‖k‖ = 1}
lemma S1_meas : MeasurableSet S1 := measurableSet_eq_fun (by fun_prop) measurable_const
lemma S1_subset : S1 ⊆ Kset := fun _ h => Or.inl h

/-- `(Δ + 1) φ = 0`: the spectral measure is carried by the unit circle. -/
def CircleField {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] (P : Measure Ω) (f : Ω → ℝ) : Prop :=
  ∃ μ, IsSpectral P f μ ∧ μ S1ᶜ = 0

/-- the diagonal mass of a measure is the sum of the squares of its atoms -/
lemma diagm_eq (F : Measure ℂ) [IsFiniteMeasure F] {p : ℂ → ℝ} (hp : ∀ k, F.real {k} = p k ^ 2)
    (hs : Summable fun k => p k ^ 4) (hc : {k | p k ≠ 0}.Countable) : diagm F = ∑' k, p k ^ 4 := by
  have hZ : MeasurableSet {q : ℂ × ℂ | (starRingEnd ℂ) (-1 : ℂ) * q.1 + q.2 = 0} := measurableSet_eq_fun (by fun_prop) measurable_const
  have e0 : ∀ k, F {k} = ENNReal.ofReal (p k ^ 2) := fun k => by
    rw [← hp, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have e1 : (F.prod F) {q : ℂ × ℂ | (starRingEnd ℂ) (-1 : ℂ) * q.1 + q.2 = 0} = ∫⁻ k, F {k} ∂F := by
    rw [Measure.prod_apply hZ]
    refine lintegral_congr fun k => ?_
    congr 1; ext l
    simp only [map_neg, map_one, neg_mul, one_mul, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h; linear_combination h
    · intro h; rw [h]; ring
  set A : Set ℂ := {k | p k ≠ 0} with hA
  have hAm : MeasurableSet A := hc.measurableSet
  have e2 : ∫⁻ k, F {k} ∂F = ∫⁻ k in A, F {k} ∂F := by
    rw [← lintegral_indicator hAm]
    refine lintegral_congr fun k => ?_
    by_cases hk : k ∈ A
    · rw [Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hk, e0]
      have : p k = 0 := by simpa [hA] using hk
      rw [this]; simp
  have e3 : ∫⁻ k in A, F {k} ∂F = ∑' k : A, ENNReal.ofReal (p k ^ 4) := by
    rw [lintegral_countable _ hc]
    refine tsum_congr fun k => ?_
    rw [e0, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have e4 : ∑' k : A, ENNReal.ofReal (p k ^ 4) = ∑' k, ENNReal.ofReal (p k ^ 4) := by
    refine tsum_subtype_eq_of_support_subset (f := fun k => ENNReal.ofReal (p k ^ 4)) fun k hk => ?_
    simp only [Function.mem_support] at hk
    intro h0
    rw [h0] at hk; simp at hk
  rw [diagm, measureReal_def, e1, e2, e3, e4, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun k => by positivity)]

/-- two unit vectors whose sum is a unit vector -/
lemma om_of_sum {k l : ℂ} (hk : ‖k‖ = 1) (hl : ‖l‖ = 1) (hkl : ‖k + l‖ = 1) : l = om * k ∨ l = om ^ 2 * k := by
  have hkn : k ≠ 0 := by rintro rfl; simp at hk
  set w := l * (starRingEnd ℂ) k with hw
  have hkk : k * (starRingEnd ℂ) k = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hk]; norm_num
  have hl' : l = w * k := by rw [hw]; linear_combination (-l) * hkk
  have h1 : ‖w‖ = 1 := by rw [hw, norm_mul, RCLike.norm_conj, hk, hl, one_mul]
  have h2 : ‖1 + w‖ = 1 := by
    have : k + l = (1 + w) * k := by linear_combination hl'
    rw [this, norm_mul, hk, mul_one] at hkl; exact hkl
  have a1 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) h1
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; nlinarith
  have a2 : (1 + w.re) ^ 2 + w.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) h2
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, one_re, one_im] at this; nlinarith
  have a3 : w.re = -1 / 2 := by linarith
  have a4 : (w.im - √3 / 2) * (w.im + √3 / 2) = 0 := by rw [a3] at a1; nlinarith [sqrt3_sq]
  have o2 : om ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
    have h := sqrt3_sq
    rw [om_eq, sq]; apply Complex.ext <;> simp <;> nlinarith
  rcases mul_eq_zero.1 a4 with h | h
  · left; rw [hl']; congr 1; rw [om_eq]; exact Complex.ext a3 (by simp only; linarith)
  · right; rw [hl']; congr 1; rw [o2]; exact Complex.ext a3 (by simp only; linarith)

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Lp ℂ 4 P}

/-- a field whose spectral measure is carried by the unit circle solves `Δ f = -f` -/
theorem helm_of_circle (hr : star f = f) (hK : ∀ᵐ k ∂(specF f), k ∈ S1) : (R4 P).Helm 1 f := by
  obtain ⟨g, hg⟩ := exists_kfield hr (hK.mono fun k hk => S1_subset hk)
  have hsm : (R4 P).Smooth f := by
    conv in f => rw [hg.sum]
    rw [Fintype.sum_bool]; exact (hg.helm true).smooth.add (hg.helm false).smooth
  refine ⟨hsm, incl_injective ?_⟩
  have hsm2 := smooth_incl hsm
  have d1 : ∀ v, MemLp (fun k => Rep.dsym v k * 1) 2 ((R2 P).spec (incl P f)) ∧
      (R2 P).D v (incl P f) = (R2 P).sp (incl P f) fun k => Rep.dsym v k * 1 := fun v => by
    refine Rep.HasD.sp (R2 P) (memLp_const 1) ?_
    rw [(R2 P).sp_one]; exact Rep.hasD_of_smooth hsm2 v
  have d2 : ∀ v, MemLp (fun k => Rep.dsym v k * (Rep.dsym v k * 1)) 2 ((R2 P).spec (incl P f)) ∧
      (R2 P).D v ((R2 P).D v (incl P f)) = (R2 P).sp (incl P f) fun k => Rep.dsym v k * (Rep.dsym v k * 1) := fun v => by
    refine Rep.HasD.sp (R2 P) (d1 v).1 ?_
    rw [← (d1 v).2]; exact Rep.hasD_of_smooth (hsm2.D v) v
  have e1 : (R2 P).D 1 ((R2 P).D 1 (incl P f)) + (R2 P).D I ((R2 P).D I (incl P f)) = (R2 P).sp (incl P f) fun _ => (-1 : ℂ) * 1 := by
    rw [(d2 1).2, (d2 I).2, ← (R2 P).sp_add (d2 1).1 (d2 I).1]
    refine (R2 P).sp_congr ((d2 1).1.add (d2 I).1) ?_
    have hK' : ∀ᵐ k ∂((R2 P).spec (incl P f)), k ∈ S1 := hK
    filter_upwards [hK'] with k hk
    have := Rep.dsym_sq_add k
    rw [show ‖k‖ = 1 from hk] at this
    push_cast at this
    linear_combination this
  rw [(R2 P).sp_smul (memLp_const 1), (R2 P).sp_one, D_incl hsm, D_incl hsm, D_incl (hsm.D 1), D_incl (hsm.D I), ← map_add] at e1
  rw [e1, map_smul]; norm_num

section ergodic
variable [ErgodicVAdd ℂ Ω P]

lemma sigma1 : (√(4/3)) ^ 2 * ((1:ℝ) ^ 2 * 1 ^ 2 - ((1 ^ 2 + 1 ^ 2 - 1 ^ 2) / 2) ^ 2) = 1 := by
  rw [Real.sq_sqrt (by norm_num)]; norm_num

lemma cubic_one (hh : (R4 P).Helm 1 f) (hr : star f = f) {a : ℂ → ℂ} (ha : IsAmp f a) :
    HasSum (fun k => 2 * tri a k) ⟪incl P f, mul4 P f f⟫_ℂ := by
  classical
  have hoff : ∀ k, ‖k‖ ≠ 1 → at4 k f = 0 := fun k hk => at4_off zero_le_one hh hk
  have haoff : ∀ k, ‖k‖ ≠ 1 → a k = 0 := fun k hk => by
    rw [← norm_eq_zero, ha.norm, hoff k hk, map_zero, norm_zero]
  have hK : KField P f fun i => if i then 0 else f := by
    refine ⟨hr, by rw [Fintype.sum_bool]; simp, fun i => ?_⟩
    cases i
    · simpa [rad] using hh
    · simpa using Rep.Helm.zero
  have h1 : ∀ k, ⟪incl P f, mul4 P (at4 k f) f⟫_ℂ = 2 * tri a k := by
    intro k
    by_cases hk : ‖k‖ = 1
    · have hkn : k ≠ 0 := by rintro rfl; simp at hk
      have hne : om * k ≠ om ^ 2 * k := by
        intro h
        have h1 := mul_right_cancel₀ hkn h
        have h2 : om = 1 := by
          have : om * (om - 1) = 0 := by linear_combination -h1
          rcases mul_eq_zero.1 this with h3 | h3
          · exact absurd h3 om_ne_zero
          · linear_combination h3
        have := om_sum; rw [h2] at this; norm_num at this
      rw [corr_eig_sum hh (at4_mem k f) hk hh zero_le_one one_pos zero_le_one rfl sigma1 {om * k, om ^ 2 * k}
        (fun l h1 h2 => by
          rcases om_of_sum hk h1 h2 with h | h <;> simp [h]),
        Finset.sum_pair hne, hK.triple ha, hK.triple ha]
      have e1 : -(k + om * k) = om ^ 2 * k := by linear_combination (-k) * om_sum
      have e2 : -(k + om ^ 2 * k) = om * k := by linear_combination (-k) * om_sum
      rw [e1, e2, tri]; ring
    · rw [hoff k hk, tri, haoff k hk]; simp
  have hap := fun (S : Finset ℂ) (δ : ℝ) (h0 : 0 ≤ δ) hδ => corr_approx hh hh hh one_pos rfl sigma1 S h0 hδ
  simp only [h1] at hap
  set C := 2 * ‖incl P f‖ * ‖incl P f‖ with hC
  have hC0 : 0 ≤ C := by positivity
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  have hs := (summable_atoms f).tendsto_cofinite_zero.eventually (gt_mem_nhds (pow_pos hδ 2))
  rw [Filter.eventually_cofinite] at hs
  refine ⟨hs.toFinset, fun T hT => ?_⟩
  have h2 := hap T δ hδ.le fun k hk => by
    have : ‖incl P (at4 k f)‖ ^ 2 < δ ^ 2 := by
      by_contra h3
      exact hk (hT (hs.mem_toFinset.2 h3))
    exact (lt_of_pow_lt_pow_left₀ 2 hδ.le this).le
  rw [dist_comm, dist_eq_norm]
  refine h2.trans_lt ?_
  have : C * δ = ε * (C / (2 * (C + 1))) := by simp only [δ]; ring
  rw [this]
  have : C / (2 * (C + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

/-- The moments of an ergodic field on the unit circle, in terms of its amplitudes. -/
theorem circBound (hh : (R4 P).Helm 1 f) (hr : star f = f) {a : ℂ → ℂ} (ha : IsAmp f a) :
    CircBound a (‖incl P f‖ ^ 2) (⟪incl P f, mul4 P f f⟫_ℂ).re (‖f‖ ^ 4) := by
  have hn : ∀ k, ((R2 P).spec (incl P f)).real {k} = ‖a k‖ ^ 2 := fun k => by
    rw [ha.norm, incl_at4, Rep.norm_atom_sq]
  have h2 : Summable fun k => ‖a k‖ ^ 2 := by simp only [ha.norm]; exact summable_atoms f
  have h4 : Summable fun k => ‖a k‖ ^ 4 := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h2.mul_left (∑' k, ‖a k‖ ^ 2))
    have := h2.le_tsum k fun _ _ => by positivity
    calc ‖a k‖ ^ 4 = ‖a k‖ ^ 2 * ‖a k‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  refine ⟨ha.conj hr, fun k hk => ?_, h2, ?_, ?_, ?_⟩
  · rw [← norm_eq_zero, ha.norm, at4_off zero_le_one hh hk, map_zero, norm_zero]
  · refine h2.tsum_le_of_sum_le fun S => ?_
    simp only [ha.norm]; exact sum_atoms_le f S
  · have := ((Complex.hasSum_iff _ _).1 (cubic_one hh hr ha)).1
    refine this.congr_fun fun k => ?_
    simp
  · have h5 := quartic_circle ⟨f, hh⟩ hr
    have h6 : diagm ((R2 P).spec (incl P f)) = ∑' k, ‖a k‖ ^ 4 := by
      refine diagm_eq _ hn h4 ((atoms_countable f).mono fun k hk => ?_)
      intro h0
      apply hk
      change ‖a k‖ = 0
      rw [ha.norm, h0, map_zero, norm_zero]
    rw [← h6]; exact h5

lemma ampl_ae (F : Lp ℂ 4 P) (l : ℂ) : ∀ᵐ ω ∂P, ampl F ω l = at4 l F ω := by
  by_cases h : at4 l F = 0
  · have h1 := Lp.coeFn_zero ℂ 4 P
    rw [← h] at h1
    filter_upwards [h1] with ω h2
    rw [ampl, if_pos h, h2]; rfl
  · exact Eventually.of_forall fun ω => by rw [ampl, if_neg h]

end ergodic

/-! ### Hexagons and stripes -/

/-- the hexagonal pattern `2t Σ_j cos(ω^j w · (x - x₀))` -/
noncomputable def hexFun (t : ℝ) (w x₀ x : ℂ) : ℝ :=
  2 * t * (Real.cos ⟪w, x - x₀⟫_ℝ + Real.cos ⟪om * w, x - x₀⟫_ℝ + Real.cos ⟪om ^ 2 * w, x - x₀⟫_ℝ)

/-- the stripe pattern `2A cos(w · (x - x₀))` -/
noncomputable def stripeFun (A : ℝ) (w x₀ x : ℂ) : ℝ := 2 * A * Real.cos ⟪w, x - x₀⟫_ℝ

/-- `φ` is, up to a translation and a rotation, the hexagonal pattern of amplitude `t` -/
def IsHex (t : ℝ) (φ : ℂ → ℝ) : Prop := ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ x₀ : ℂ, ∀ᵐ x : ℂ, φ x = hexFun t w x₀ x
/-- `φ` is, up to a translation and a rotation, the stripe pattern of amplitude `A` -/
def IsStripe (A : ℝ) (φ : ℂ → ℝ) : Prop := ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ x₀ : ℂ, ∀ᵐ x : ℂ, φ x = stripeFun A w x₀ x

lemma phase_one {w : ℂ} (hw : ‖w‖ = 1) (z0 z1 : ℂ) : ∃ x₀ : ℂ, z0 = ‖z0‖ * cexp (-(⟪w, x₀⟫_ℝ : ℂ) * I) ∧
    z1 = ‖z1‖ * cexp (-(⟪om * w, x₀⟫_ℝ : ℂ) * I) := by
  have h3 := sqrt3_sq
  have hww : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hw
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; nlinarith
  let α : ℝ := -z0.arg
  let β : ℝ := (-z1.arg + α / 2) * (2 * √3 / 3)
  refine ⟨((α : ℂ) + β * I) * w, ?_, ?_⟩
  · have e : ⟪w, ((α : ℂ) + β * I) * w⟫_ℝ = α := by
      simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.add_re, Complex.add_im,
        ofReal_re, ofReal_im, I_re, I_im]
      linear_combination α * hww
    rw [e]; simp only [α]; push_cast; rw [neg_neg]; exact (Complex.norm_mul_exp_arg_mul_I z0).symm
  · have e : ⟪om * w, ((α : ℂ) + β * I) * w⟫_ℝ = -z1.arg := by
      rw [om_eq]
      simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.add_re, Complex.add_im,
        ofReal_re, ofReal_im, I_re, I_im]
      have : β * (√3 / 2) = -z1.arg + α / 2 := by simp only [β]; linear_combination ((-z1.arg + α / 2) / 3) * h3
      linear_combination (-α / 2 + β * (√3 / 2)) * hww + this
    rw [e]; push_cast; rw [neg_neg]; exact (Complex.norm_mul_exp_arg_mul_I z1).symm

/-- three amplitudes of the same modulus and with positive product come from a translation -/
lemma phase_three {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : 0 < t) {z0 z1 z2 : ℂ} (h0 : ‖z0‖ = t) (h1 : ‖z1‖ = t)
    (h2 : z0 * z1 * z2 = (t : ℂ) ^ 3) : ∃ x₀ : ℂ, z0 = t * cexp (-(⟪w, x₀⟫_ℝ : ℂ) * I) ∧
    z1 = t * cexp (-(⟪om * w, x₀⟫_ℝ : ℂ) * I) ∧ z2 = t * cexp (-(⟪om ^ 2 * w, x₀⟫_ℝ : ℂ) * I) := by
  obtain ⟨x₀, e0, e1⟩ := phase_one hw z0 z1
  rw [h0] at e0; rw [h1] at e1
  refine ⟨x₀, e0, e1, ?_⟩
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e2 : ⟪om ^ 2 * w, x₀⟫_ℝ = -⟪w, x₀⟫_ℝ - ⟪om * w, x₀⟫_ℝ := by
    have : om ^ 2 * w = -w - om * w := by linear_combination w * om_sum
    rw [this, inner_sub_left, inner_neg_left]
  have e3 : cexp (-(⟪w, x₀⟫_ℝ : ℂ) * I) * cexp (-(⟪om * w, x₀⟫_ℝ : ℂ) * I) * cexp (-(⟪om ^ 2 * w, x₀⟫_ℝ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, e2]; push_cast
    rw [← Complex.exp_zero]; congr 1; ring
  have hne : z0 * z1 ≠ 0 := mul_ne_zero (by rw [← norm_ne_zero_iff, h0]; exact ht.ne') (by rw [← norm_ne_zero_iff, h1]; exact ht.ne')
  refine mul_left_cancel₀ hne ?_
  rw [h2]
  conv_rhs => rw [e0, e1]
  linear_combination (-(t : ℂ) ^ 3) * e3

lemma re_phase (t : ℝ) (l x x₀ : ℂ) : (cexp ((⟪l, x⟫_ℝ : ℂ) * I) * (t * cexp (-(⟪l, x₀⟫_ℝ : ℂ) * I))).re = t * Real.cos ⟪l, x - x₀⟫_ℝ := by
  have : cexp ((⟪l, x⟫_ℝ : ℂ) * I) * (t * cexp (-(⟪l, x₀⟫_ℝ : ℂ) * I)) = (t : ℂ) * cexp ((⟪l, x - x₀⟫_ℝ : ℂ) * I) := by
    rw [mul_left_comm, ← Complex.exp_add, inner_sub_right]; congr 2; push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

section samples
variable [ErgodicVAdd ℂ Ω P] {φ : Ω → ℝ}

/-- the values of a field with finitely many atoms along an orbit -/
lemma orbit_sum (hf : MemLp φ 4 P) (T : Finset ℂ) (hT : toL4 hf = ∑ l ∈ T, at4 l (toL4 hf)) :
    ∀ᵐ ω ∂P, ∀ᵐ x : ℂ, (φ (x +ᵥ ω) : ℂ) = ∑ l ∈ T, cexp ((⟪l, x⟫_ℝ : ℂ) * I) * at4 l (toL4 hf) ω := by
  set F := toL4 hf with hF
  have h1 : ∀ᵐ ω ∂P, (φ ω : ℂ) = ∑ l ∈ T, (at4 l F : Ω → ℂ) ω := by
    have h2 := Lp.coeFn_finsetSum T fun l => at4 l F
    rw [← hT] at h2
    filter_upwards [h2, toL4_coe hf] with ω g1 g2
    rw [← g2, ← hF, g1, Finset.sum_apply]
  have h3 : ∀ l ∈ T, ∀ᵐ ω ∂P, ∀ᵐ x : ℂ, (at4 l F : Ω → ℂ) (x +ᵥ ω) = cexp ((⟪l, x⟫_ℝ : ℂ) * I) * (at4 l F : Ω → ℂ) ω := by
    intro l _
    have hz : Measurable (at4 l F : Ω → ℂ) := (Lp.stronglyMeasurable _).measurable
    have hm : MeasurableSet {z : Ω × ℂ | (at4 l F : Ω → ℂ) (z.2 +ᵥ z.1) = cexp ((⟪l, z.2⟫_ℝ : ℂ) * I) * (at4 l F : Ω → ℂ) z.1} :=
      measurableSet_eq_fun (hz.comp (MeasurableVAdd₂.measurable_vadd.comp measurable_swap))
        ((Measurable.cexp (by fun_prop)).mul (hz.comp measurable_fst))
    refine (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure ℂ)) hm).2 (Eventually.of_forall fun x => ?_)
    filter_upwards [(at4_isEig l F).eig x] with ω g
    rw [g, conj_chr_eq]
  have h4 := (Finset.eventually_all T).2 h3
  filter_upwards [ae_orbit h1, h4] with ω g1 g2
  filter_upwards [g1, (Finset.eventually_all T).2 g2] with x k1 k2
  rw [k1]
  exact Finset.sum_congr rfl fun l hl => k2 l hl

/-- **One circle, ergodic fields.** The lower bound, and the sample functions in the case of equality. -/
theorem circle_ergodic (hf : MemLp φ 4 P) (hc : CircleField P φ) (r : ℝ) :
    gs r (√((∫ ω, φ ω ^ 2 ∂P) / 6)) ≤ energyF P r φ ∧
    (energyF P r φ = gs r (√((∫ ω, φ ω ^ 2 ∂P) / 6)) → 0 < √((∫ ω, φ ω ^ 2 ∂P) / 6) →
      (√((∫ ω, φ ω ^ 2 ∂P) / 6) < 1 / 3 → ∀ᵐ ω ∂P, IsHex (√((∫ ω, φ ω ^ 2 ∂P) / 6)) fun x => φ (x +ᵥ ω)) ∧
      (1 / 3 < √((∫ ω, φ ω ^ 2 ∂P) / 6) → ∀ᵐ ω ∂P, IsStripe (√3 * √((∫ ω, φ ω ^ 2 ∂P) / 6)) fun x => φ (x +ᵥ ω))) := by
  have hr := toL4_real hf
  have hK : ∀ᵐ k ∂(specF (toL4 hf)), k ∈ S1 := by
    obtain ⟨μ, h1, h2⟩ := hc
    rw [← h1.unique (isSpectral_specF hf)]; exact h2
  have hh := helm_of_circle hr hK
  have hcb : ∀ a, IsAmp (toL4 hf) a → CircBound a (∫ ω, φ ω ^ 2 ∂P) (∫ ω, φ ω ^ 3 ∂P) (∫ ω, φ ω ^ 4 ∂P) := fun a ha => by
    have := circBound hh hr ha
    rwa [m2_eq, m3_eq, m4_eq] at this
  rw [energyF_eq hf]
  set m := ∫ ω, φ ω ^ 2 ∂P with hm
  obtain ⟨ω₀, h0⟩ := (ae_isAmp (toL4 hf)).exists
  have hb := hcb _ h0
  refine ⟨hb.lower r, fun he hs => ?_⟩
  set F := toL4 hf with hF
  have hm0 : 0 < m := by
    by_contra h1
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith)] at hs; exact lt_irrefl _ hs
  obtain ⟨k, hk1, hk0, hS, hp, hD⟩ := hb.equality hm0 he
  have hkn : k ≠ 0 := by rintro rfl; simp at hk1
  set s := √(m / 6) with hsdef
  -- the field is the sum of the atoms of one hexagon
  have hT : F = ∑ l ∈ hexPts k, at4 l F := by
    have h4 := (R2 P).norm_sub_atoms (hexPts k) (incl P F)
    simp only [← incl_at4] at h4
    simp only [h0.norm] at hS
    rw [m2_eq, ← hm, hS, sub_self, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, ← map_sum] at h4
    exact incl_injective h4
  have hsum0 : k + om * k + om ^ 2 * k = 0 := by linear_combination k * om_sum
  -- the invariants of the amplitudes are the same at almost all points
  have hinv : ∀ᵐ ω ∂P, IsAmp F (ampl F ω) ∧ (∀ l, ‖ampl F ω l‖ = ‖ampl F ω₀ l‖) ∧ tri (ampl F ω) k = tri (ampl F ω₀) k := by
    filter_upwards [ae_isAmp F] with ω h
    exact ⟨h, fun l => by rw [h.norm, h0.norm], by rw [tri, tri, h.three _ _ _ hsum0, h0.three _ _ _ hsum0]⟩
  -- sample functions
  have hsmp : ∀ᵐ ω ∂P, ∀ᵐ x : ℂ, φ (x +ᵥ ω) = 2 * (cexp ((⟪k, x⟫_ℝ : ℂ) * I) * ampl F ω k).re
      + 2 * (cexp ((⟪om * k, x⟫_ℝ : ℂ) * I) * ampl F ω (om * k)).re + 2 * (cexp ((⟪om ^ 2 * k, x⟫_ℝ : ℂ) * I) * ampl F ω (om ^ 2 * k)).re := by
    have h5 := (Finset.eventually_all (hexPts k)).2 fun l _ => ampl_ae F l
    filter_upwards [orbit_sum hf (hexPts k) hT, h5, hinv] with ω g1 g2 ⟨g3, _⟩
    filter_upwards [g1] with x g4
    rw [Finset.sum_congr rfl fun l hl => by rw [← hF, ← g2 l hl], sum_hexPts hkn] at g4
    have hcj : ∀ l, cexp ((⟪-l, x⟫_ℝ : ℂ) * I) * ampl F ω (-l) = (starRingEnd ℂ) (cexp ((⟪l, x⟫_ℝ : ℂ) * I) * ampl F ω l) := by
      intro l
      rw [g3.conj hr, map_mul, ← Complex.exp_conj, inner_neg_left, map_mul, conj_ofReal, conj_I]
      congr 2; push_cast; ring
    rw [hcj, hcj, hcj] at g4
    have g5 := congrArg Complex.re g4
    simp only [Complex.add_re, Complex.conj_re, ofReal_re] at g5
    rw [g5]; ring
  have hsq := CircBound.pk_sq (a := ampl F ω₀) k
  rw [hp] at hsq
  have hle := CircBound.tri_le (a := ampl F ω₀) k
  constructor
  · intro h13
    obtain ⟨n1, n2, n3, n4⟩ := hexD_eq_small hs h13 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hsq hle hD
    have n5 : tri (ampl F ω₀) k = (s : ℂ) ^ 3 := by
      have h7 : ‖tri (ampl F ω₀) k‖ = s ^ 3 := by rw [tri, norm_mul, norm_mul, n1, n2, n3]; ring
      have h8 : (tri (ampl F ω₀) k).im = 0 := by
        have h9 := Complex.normSq_eq_norm_sq (tri (ampl F ω₀) k)
        rw [Complex.normSq_apply, h7, n4] at h9
        have : (tri (ampl F ω₀) k).im * (tri (ampl F ω₀) k).im = 0 := by linarith
        exact mul_self_eq_zero.1 this
      apply Complex.ext
      · rw [n4, ← ofReal_pow, ofReal_re]
      · rw [h8, ← ofReal_pow, ofReal_im]
    filter_upwards [hinv, hsmp] with ω ⟨_, g2, g3⟩ g4
    obtain ⟨x₀, p0, p1, p2⟩ := phase_three hk1 hs ((g2 k).trans n1) ((g2 _).trans n2) (g3.trans n5)
    refine ⟨k, hk1, x₀, ?_⟩
    filter_upwards [g4] with x g5
    rw [g5, p0, p1, p2, re_phase, re_phase, re_phase, hexFun]; ring
  · intro h13
    have h6 := hexD_eq_large h13 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hsq hle hD
    have n0 : 0 < ‖ampl F ω₀ k‖ := norm_pos_iff.2 hk0
    have n2 : ‖ampl F ω₀ (om * k)‖ = 0 := by
      by_contra h7
      have : 0 < ‖ampl F ω₀ k‖ ^ 2 * ‖ampl F ω₀ (om * k)‖ ^ 2 := by positivity
      nlinarith [mul_nonneg (sq_nonneg ‖ampl F ω₀ (om * k)‖) (sq_nonneg ‖ampl F ω₀ (om ^ 2 * k)‖),
        mul_nonneg (sq_nonneg ‖ampl F ω₀ k‖) (sq_nonneg ‖ampl F ω₀ (om ^ 2 * k)‖)]
    have n3 : ‖ampl F ω₀ (om ^ 2 * k)‖ = 0 := by
      by_contra h7
      have : 0 < ‖ampl F ω₀ k‖ ^ 2 * ‖ampl F ω₀ (om ^ 2 * k)‖ ^ 2 := by positivity
      nlinarith [mul_nonneg (sq_nonneg ‖ampl F ω₀ (om * k)‖) (sq_nonneg ‖ampl F ω₀ (om ^ 2 * k)‖),
        mul_nonneg (sq_nonneg ‖ampl F ω₀ k‖) (sq_nonneg ‖ampl F ω₀ (om * k)‖)]
    have n1 : ‖ampl F ω₀ k‖ = √3 * s := by
      rw [n2, n3] at hsq
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
    filter_upwards [hinv, hsmp] with ω ⟨_, g2, g3⟩ g4
    obtain ⟨x₀, p0, -⟩ := phase_one hk1 (ampl F ω k) 0
    rw [g2 k, n1] at p0
    have p1 : ampl F ω (om * k) = 0 := norm_eq_zero.1 ((g2 _).trans n2)
    have p2 : ampl F ω (om ^ 2 * k) = 0 := norm_eq_zero.1 ((g2 _).trans n3)
    refine ⟨k, hk1, x₀, ?_⟩
    filter_upwards [g4] with x g5
    rw [g5, p0, p1, p2, re_phase, stripeFun]; simp only [mul_zero, Complex.zero_re, add_zero]; ring

end samples
end Dodecagonal
