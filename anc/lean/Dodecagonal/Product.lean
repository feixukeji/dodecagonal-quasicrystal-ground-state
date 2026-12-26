import Dodecagonal.Koopman
import Dodecagonal.Atoms
import Dodecagonal.Helm

/-! # Products of fields in `L⁴` and `L²` -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

instance fact4 : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
instance holder442 : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

variable (P) in
/-- translations on `L²` -/
noncomputable def R2 : Rep (Lp ℂ 2 P) where
  U := koop P ℂ 2
  zero' := koop_zero
  add' := koop_add
  cont' := continuous_koop (by simp)

variable (P) in
/-- translations on `L⁴` -/
noncomputable def R4 : Rep (Lp ℂ 4 P) where
  U := koop P ℂ 4
  zero' := koop_zero
  add' := koop_add
  cont' := continuous_koop (by simp)

lemma R2_coe (x : ℂ) (f : Lp ℂ 2 P) : (R2 P).U x f =ᵐ[P] fun ω => f (x +ᵥ ω) := coeFn_koop x f
lemma R4_coe (x : ℂ) (f : Lp ℂ 4 P) : (R4 P).U x f =ᵐ[P] fun ω => f (x +ᵥ ω) := coeFn_koop x f

lemma ae_shift (P : Measure Ω) [VAddInvariantMeasure ℂ Ω P] (x : ℂ) {p : Ω → Prop}
    (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂P, p (x +ᵥ ω) :=
  (mp_vadd P x).quasiMeasurePreserving.ae h

variable (P) in
/-- the product `L⁴ × L⁴ → L²` -/
noncomputable def mul4 : Lp ℂ 4 P →L[ℂ] Lp ℂ 4 P →L[ℂ] Lp ℂ 2 P :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL P 4 4 2

lemma mul4_coe (b c : Lp ℂ 4 P) : mul4 P b c =ᵐ[P] fun ω => b ω * c ω :=
  ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℂ ℂ) b c

lemma mul4_norm_le (b c : Lp ℂ 4 P) : ‖mul4 P b c‖ ≤ ‖b‖ * ‖c‖ := by
  have h := ContinuousLinearMap.norm_holder_apply_apply_le (r := 2) (ContinuousLinearMap.mul ℂ ℂ) b c
  refine h.trans ?_
  have : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℂ ℂ
  have h1 : 0 ≤ ‖b‖ * ‖c‖ := by positivity
  nlinarith

lemma mul4_equiv (x : ℂ) (b c : Lp ℂ 4 P) :
    (R2 P).U x (mul4 P b c) = mul4 P ((R4 P).U x b) ((R4 P).U x c) := by
  apply Lp.ext
  filter_upwards [R2_coe x (mul4 P b c), ae_shift P x (mul4_coe b c),
    mul4_coe ((R4 P).U x b) ((R4 P).U x c), R4_coe x b, R4_coe x c] with ω h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

variable (P) in
/-- the constant function `1` -/
noncomputable def one4 : Lp ℂ 4 P := Lp.const 4 P 1

lemma one4_coe : one4 P =ᵐ[P] fun _ => 1 := Lp.coeFn_const _ _ _

variable (P) in
/-- the inclusion `L⁴ ⊆ L²` -/
noncomputable def incl : Lp ℂ 4 P →L[ℂ] Lp ℂ 2 P := (mul4 P).flip (one4 P)

lemma incl_coe (b : Lp ℂ 4 P) : incl P b =ᵐ[P] b := by
  filter_upwards [mul4_coe b (one4 P), one4_coe (P := P)] with ω h1 h2
  show mul4 P b (one4 P) ω = _
  rw [h1, h2, mul_one]

lemma incl_injective : Function.Injective (incl P) := by
  intro b c h
  apply Lp.ext
  filter_upwards [incl_coe b, incl_coe c] with ω h1 h2
  rw [← h1, ← h2, h]

lemma incl_equiv (x : ℂ) (b : Lp ℂ 4 P) : (R2 P).U x (incl P b) = incl P ((R4 P).U x b) := by
  apply Lp.ext
  filter_upwards [R2_coe x (incl P b), ae_shift P x (incl_coe b), incl_coe ((R4 P).U x b),
    R4_coe x b] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-! ### Complex conjugation -/

lemma star_coe {p : ℝ≥0∞} (b : Lp ℂ p P) : (star b : Lp ℂ p P) =ᵐ[P] fun ω => (starRingEnd ℂ) (b ω) :=
  Lp.coeFn_star b

lemma norm_star4 {p : ℝ≥0∞} (b : Lp ℂ p P) : ‖star b‖ = ‖b‖ := by
  apply le_antisymm
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [star_coe b] with ω h; rw [h, RCLike.norm_conj]
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [star_coe b] with ω h; rw [h, RCLike.norm_conj]

lemma R4_star (x : ℂ) (b : Lp ℂ 4 P) : (R4 P).U x (star b) = star ((R4 P).U x b) := by
  apply Lp.ext
  filter_upwards [R4_coe x (star b), ae_shift P x (star_coe b), star_coe ((R4 P).U x b),
    R4_coe x b] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4]

lemma R2_star (x : ℂ) (b : Lp ℂ 2 P) : (R2 P).U x (star b) = star ((R2 P).U x b) := by
  apply Lp.ext
  filter_upwards [R2_coe x (star b), ae_shift P x (star_coe b), star_coe ((R2 P).U x b),
    R2_coe x b] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4]

lemma mul4_star (b c : Lp ℂ 4 P) : star (mul4 P b c) = mul4 P (star b) (star c) := by
  apply Lp.ext
  filter_upwards [star_coe (mul4 P b c), mul4_coe b c, mul4_coe (star b) (star c), star_coe b,
    star_coe c] with ω h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, map_mul]

lemma incl_star (b : Lp ℂ 4 P) : incl P (star b) = star (incl P b) := by
  apply Lp.ext
  filter_upwards [incl_coe (star b), star_coe b, star_coe (incl P b), incl_coe b] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-! ### Inner products -/

lemma inner2 (f g : Lp ℂ 2 P) : ⟪f, g⟫_ℂ = ∫ ω, (starRingEnd ℂ) (f ω) * g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [RCLike.inner_apply]; ring

lemma inner_incl_mul (u b c : Lp ℂ 4 P) :
    ⟪incl P u, mul4 P b c⟫_ℂ = ⟪mul4 P u (star b), incl P c⟫_ℂ := by
  rw [inner2, inner2]
  refine integral_congr_ae ?_
  filter_upwards [incl_coe u, mul4_coe b c, mul4_coe u (star b), star_coe b, incl_coe c]
    with ω h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, map_mul, Complex.conj_conj]; ring

lemma inner_mul_mul (b c b' c' : Lp ℂ 4 P) :
    ⟪mul4 P b c, mul4 P b' c'⟫_ℂ = ⟪mul4 P b (star b'), mul4 P (star c) c'⟫_ℂ := by
  rw [inner2, inner2]
  refine integral_congr_ae ?_
  filter_upwards [mul4_coe b c, mul4_coe b' c', mul4_coe b (star b'), mul4_coe (star c) c',
    star_coe b', star_coe c] with ω h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]; simp only [map_mul, Complex.conj_conj]; ring

/-! ### Transfer from `L⁴` to `L²` -/

lemma smooth_incl {b : Lp ℂ 4 P} (hb : (R4 P).Smooth b) : (R2 P).Smooth (incl P b) := by
  have h : ContDiff ℝ _ fun y : ℂ => ((incl P).restrictScalars ℝ) ((R4 P).U y b) :=
    ((incl P).restrictScalars ℝ).contDiff.comp hb
  rw [Rep.Smooth, funext fun y => incl_equiv y b]; exact h

lemma D_incl {b : Lp ℂ 4 P} (hb : (R4 P).Smooth b) (v : ℂ) :
    (R2 P).D v (incl P b) = incl P ((R4 P).D v b) := by
  have h := (((incl P).restrictScalars ℝ).hasFDerivAt).comp (0:ℂ) (hb.hasFDerivAt 0)
  have h2 : HasFDerivAt (fun y : ℂ => (R2 P).U y (incl P b)) _ 0 :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun y => incl_equiv y b)
  refine (congrArg (fun L : ℂ →L[ℝ] Lp ℂ 2 P => L v) h2.fderiv).trans ?_
  show incl P ((R4 P).U 0 ((R4 P).D v b)) = _
  rw [(R4 P).zero']

lemma helm_incl {ρ : ℝ} {b : Lp ℂ 4 P} (hb : (R4 P).Helm ρ b) : (R2 P).Helm ρ (incl P b) := by
  refine ⟨smooth_incl hb.smooth, ?_⟩
  rw [D_incl hb.smooth, D_incl (hb.smooth.D 1), D_incl hb.smooth, D_incl (hb.smooth.D I), ← map_add,
    hb.eq, map_smul]

/-! ### Ergodicity -/

section ergodic
variable [ErgodicVAdd ℂ Ω P]

/-- An invariant measurable function is constant. -/
lemma const_of_invariant {g : Ω → ℂ} (hg : AEStronglyMeasurable g P)
    (h : ∀ x : ℂ, (fun ω => g (x +ᵥ ω)) =ᵐ[P] g) : ∃ c, g =ᵐ[P] fun _ => c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  have hm : NullMeasurableSet (g ⁻¹' U) P := hg.aemeasurable.nullMeasurable hU
  have := aeconst_of_forall_preimage_vadd_ae_eq ℂ hm fun x => by
    refine ((h x).mono fun ω hω => ?_).set_eq
    simp only [Set.mem_preimage]
    exact Iff.of_eq (congrArg (· ∈ U) hω)
  rcases eventuallyConst_set'.1 this with h1 | h1
  · right; exact eventuallyEq_empty.1 h1
  · left; exact eventuallyEq_univ.1 h1

lemma eig_mul {k l : ℂ} {f g : Lp ℂ 2 P} (hf : f ∈ (R2 P).eig k) (hg : g ∈ (R2 P).eig l) (x : ℂ) :
    ∀ᵐ ω ∂P, f (x +ᵥ ω) * g (x +ᵥ ω) = (starRingEnd ℂ) (chr (k + l) x) * (f ω * g ω) := by
  have h1 := hf x
  have h2 := hg x
  have h1' := R2_coe x f
  have h2' := R2_coe x g
  rw [h1] at h1'
  rw [h2] at h2'
  filter_upwards [h1', h2', Lp.coeFn_smul ((starRingEnd ℂ) (chr k x)) f,
    Lp.coeFn_smul ((starRingEnd ℂ) (chr l x)) g] with ω a1 a2 a3 a4
  rw [← a1, ← a2, a3, a4, chr_add_left, map_mul]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- eigenfunctions along the action -/
lemma eig_ae {k : ℂ} {f : Lp ℂ 2 P} (hf : f ∈ (R2 P).eig k) (x : ℂ) :
    ∀ᵐ ω ∂P, f (x +ᵥ ω) = (starRingEnd ℂ) (chr k x) * f ω := by
  have h1' := R2_coe x f
  rw [hf x] at h1'
  filter_upwards [h1', Lp.coeFn_smul ((starRingEnd ℂ) (chr k x)) f] with ω a1 a3
  rw [← a1, a3]; rfl

/-- The modulus of an eigenfunction is constant. -/
lemma eig_norm_const {k : ℂ} {f : Lp ℂ 2 P} (hf : f ∈ (R2 P).eig k) :
    ∀ᵐ ω ∂P, ‖f ω‖ = ‖f‖ := by
  obtain ⟨c, hc⟩ := const_of_invariant (P := P) (g := fun ω => ((‖f ω‖ ^ 2 : ℝ) : ℂ))
    (by
      have := (Lp.aestronglyMeasurable f).norm.pow 2
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable this)
    (fun x => by
      filter_upwards [eig_ae hf x] with ω h
      rw [h, norm_mul, RCLike.norm_conj, chr_norm, one_mul])
  have e : (‖f‖ ^ 2 : ℝ) = c := by
    have h1 : ⟪f, f⟫_ℂ = ∫ ω, ((‖f ω‖ ^ 2 : ℝ) : ℂ) ∂P := by
      rw [inner2]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      rw [Complex.conj_mul']; push_cast; rfl
    rw [inner_self_eq_norm_sq_to_K, integral_congr_ae hc] at h1
    simpa using h1
  filter_upwards [hc] with ω h
  rw [← e] at h
  have h2 : ‖f ω‖ ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- Eigenfunctions are bounded, hence in `L⁴`. -/
lemma eig_lift {k : ℂ} {f : Lp ℂ 2 P} (hf : f ∈ (R2 P).eig k) : ∃ g : Lp ℂ 4 P, incl P g = f := by
  have h : MemLp f 4 P := MemLp.of_bound (Lp.aestronglyMeasurable f) ‖f‖
    ((eig_norm_const hf).mono fun ω h => h.le)
  refine ⟨h.toLp f, Lp.ext ?_⟩
  filter_upwards [incl_coe (h.toLp f), h.coeFn_toLp] with ω h1 h2
  rw [h1, h2]

/-- Invariant vectors are constant. -/
lemma atom_zero (f : Lp ℂ 2 P) : (R2 P).atom 0 f = Lp.const 2 P (∫ ω, f ω ∂P) := by
  obtain ⟨c, hc⟩ := const_of_invariant (P := P) (Lp.aestronglyMeasurable ((R2 P).atom 0 f)) fun x => by
    filter_upwards [eig_ae ((R2 P).atom_mem 0 f) x] with ω h
    rw [h, chr_zero_left]; simp
  have h1 : Lp.const 2 P (1:ℂ) ∈ (R2 P).eig 0 := by
    intro x
    apply Lp.ext
    filter_upwards [R2_coe x (Lp.const 2 P (1:ℂ)), ae_shift P x (Lp.coeFn_const 2 P (1:ℂ)),
      Lp.coeFn_const 2 P (1:ℂ), Lp.coeFn_smul ((starRingEnd ℂ) (chr 0 x)) (Lp.const 2 P (1:ℂ))] with ω a b c d
    rw [a, b, d, Pi.smul_apply, c, chr_zero_left]; simp
  have hci : c = ∫ ω, f ω ∂P := by
    have e1 : ⟪Lp.const 2 P (1:ℂ), (R2 P).atom 0 f⟫_ℂ = ⟪Lp.const 2 P (1:ℂ), f⟫_ℂ := by
      rw [Rep.atom, ← Submodule.inner_starProjection_left_eq_right]
      congr 1; exact (R2 P).atom_eq_self h1
    have e2 : ∀ g : Lp ℂ 2 P, ⟪Lp.const 2 P (1:ℂ), g⟫_ℂ = ∫ ω, g ω ∂P := by
      intro g
      rw [inner2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 P (1:ℂ)] with ω h
      rw [h]; simp
    rw [e2, e2, integral_congr_ae hc] at e1
    simpa using e1
  apply Lp.ext
  filter_upwards [hc, Lp.coeFn_const 2 P (∫ ω, f ω ∂P)] with ω a b
  rw [a, b, hci]; rfl

end ergodic

end Dodecagonal
