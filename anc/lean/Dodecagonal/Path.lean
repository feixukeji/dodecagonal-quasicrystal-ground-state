import Dodecagonal.Resolvent

/-! # The path space

Fields with finite elastic energy have continuous sample functions, and can be realized on the Polish
space `C(ℂ, ℝ)` with the action by translations. -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

/-- The space of continuous functions on the plane, with translations. -/
def Path := C(ℂ, ℝ)

namespace Path
instance : TopologicalSpace Path := inferInstanceAs (TopologicalSpace C(ℂ, ℝ))
instance : MeasurableSpace Path := inferInstanceAs (MeasurableSpace C(ℂ, ℝ))
instance : BorelSpace Path := inferInstanceAs (BorelSpace C(ℂ, ℝ))
instance : PolishSpace Path := by
  let _ := UniformSpace.metricSpace C(ℂ, ℝ)
  exact inferInstanceAs (PolishSpace C(ℂ, ℝ))
instance : FunLike Path ℂ ℝ := inferInstanceAs (FunLike C(ℂ, ℝ) ℂ ℝ)
instance : ContinuousMapClass Path ℂ ℝ := inferInstanceAs (ContinuousMapClass C(ℂ, ℝ) ℂ ℝ)
noncomputable instance : Zero Path := inferInstanceAs (Zero C(ℂ, ℝ))

lemma ext {g h : Path} (e : ∀ x, g x = h x) : g = h := ContinuousMap.ext (f := g) (g := h) e

/-- a continuous function as a path -/
def mk (h : ℂ → ℝ) (hc : Continuous h) : Path := (⟨h, hc⟩ : C(ℂ, ℝ))
lemma mk_apply (h : ℂ → ℝ) (hc : Continuous h) (x : ℂ) : mk h hc x = h x := rfl
lemma zero_apply (x : ℂ) : (0 : Path) x = 0 := rfl

/-- the translation `y ↦ y + x` -/
noncomputable def tr (x : ℂ) : C(ℂ, ℂ) := ⟨fun y => y + x, by fun_prop⟩

noncomputable instance : AddAction ℂ Path where
  vadd x g := ContinuousMap.comp (g : C(ℂ, ℝ)) (tr x)
  zero_vadd g := ext fun y => by change g (y + 0) = g y; rw [add_zero]
  add_vadd x y g := ext fun z => by change g (z + (x + y)) = g (z + x + y); rw [add_assoc]

lemma vadd_apply (x : ℂ) (g : Path) (y : ℂ) : (x +ᵥ g) y = g (y + x) := rfl
lemma vadd_zero_apply (x : ℂ) (g : Path) : (x +ᵥ g) 0 = g x := by rw [vadd_apply, zero_add]

instance : ContinuousVAdd ℂ Path := ⟨by
  let T : C(ℂ, C(ℂ, ℂ)) := ContinuousMap.curry ⟨fun q : ℂ × ℂ => q.2 + q.1, by fun_prop⟩
  have h : Continuous fun p : ℂ × C(ℂ, ℝ) => p.2.comp (T p.1) :=
    continuous_snd.compCM (T.continuous.comp continuous_fst)
  exact h⟩

instance : SecondCountableTopology Path := inferInstanceAs (SecondCountableTopology C(ℂ, ℝ))
instance : MeasurableVAdd₂ ℂ Path := ⟨(continuous_vadd (M := ℂ) (X := Path)).measurable⟩

lemma continuous_eval (x : ℂ) : Continuous fun g : Path => g x := continuous_eval_const (F := C(ℂ, ℝ)) x

lemma measurable_iff {Z : Type*} [MeasurableSpace Z] {Φ : Z → Path} :
    Measurable Φ ↔ ∀ x : ℂ, Measurable fun z => Φ z x := ContinuousMap.measurable_iff_eval (X := ℂ) (Y := ℝ)

/-- the field on path space: the value at the origin -/
def f₀ (g : Path) : ℝ := g 0
lemma f₀_continuous : Continuous f₀ := continuous_eval 0
lemma f₀_vadd (x : ℂ) (g : Path) : f₀ (x +ᵥ g) = g x := vadd_zero_apply x g

end Path

section model
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]

/-- the weight `e^{-|y|/2}` -/
noncomputable def Wt (y : ℂ) : ℝ := Real.exp (-(1 / 2 * ‖y‖))
lemma Wt_continuous : Continuous Wt := by unfold Wt; fun_prop
lemma Wt_pos (y : ℂ) : 0 < Wt y := Real.exp_pos _
lemma Wt_integrable : Integrable Wt := expw_integrable (by norm_num)
lemma Wt_sub (x y : ℂ) : Wt (y - x) ≤ Real.exp (1 / 2 * ‖x‖) * Wt y := by
  rw [Wt, Wt, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := norm_sub_norm_le y (x)
  have h2 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  linarith

/-- points whose orbit is locally integrable with moderate growth -/
def Good (g : Ω → ℝ) (ω : Ω) : Prop := Integrable fun y : ℂ => Wt y * g (y +ᵥ ω)

/-- the smoothed sample function -/
noncomputable def pf (g : Ω → ℝ) (ω : Ω) (x : ℂ) : ℝ := ∫ y : ℂ, Kr (y - x) * g (y +ᵥ ω)

variable {g : Ω → ℝ}

lemma orbit_meas (hg : Measurable g) (ω : Ω) : Measurable fun y : ℂ => g (y +ᵥ ω) :=
  hg.comp (MeasurableVAdd₂.measurable_vadd.comp measurable_prodMk_right)

lemma good_shift (hg : Measurable g) {ω : Ω} (h : Good g ω) (x : ℂ) : Good g (x +ᵥ ω) := by
  have h1 : Integrable fun y : ℂ => Wt (y - x) * g (y +ᵥ ω) := by
    refine (h.const_mul (Real.exp (1 / 2 * ‖x‖))).norm.mono'
      ((Wt_continuous.measurable.comp (measurable_sub_const x)).mul (orbit_meas hg ω)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_mul, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (Wt_pos _).le, Real.norm_of_nonneg (Wt_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Wt_sub x y
  have h2 := h1.comp_add_right x
  refine h2.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [add_sub_cancel_right, add_vadd]

lemma good_iff (hg : Measurable g) (x : ℂ) (ω : Ω) : Good g (x +ᵥ ω) ↔ Good g ω := by
  refine ⟨fun h => ?_, fun h => good_shift hg h x⟩
  have := good_shift hg h (-x)
  rwa [neg_vadd_vadd] at this

lemma pf_shift (g : Ω → ℝ) (x : ℂ) (ω : Ω) (z : ℂ) : pf g (x +ᵥ ω) z = pf g ω (z + x) := by
  rw [pf, pf]
  conv_rhs => rw [← integral_add_right_eq_self _ x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [add_vadd]; congr 2; ring

lemma pf_continuous (hg : Measurable g) {ω : Ω} (h : Good g ω) : Continuous (pf g ω) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine continuousAt_of_dominated (bound := fun y => ‖Real.exp (1 / 2 * (‖x₀‖ + 1)) * (Wt y * g (y +ᵥ ω))‖) ?_ ?_
    (h.const_mul _).norm ?_
  · exact Eventually.of_forall fun x =>
      ((Kr_continuous.measurable.comp (measurable_sub_const x)).mul (orbit_meas hg ω)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul, norm_mul, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (Kr_nonneg _), Real.norm_of_nonneg (Wt_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (Kr_le _).trans ((Wt_sub x y).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Wt_pos _).le))
    have h1 : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have h2 : ‖x - x₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
      have h3 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
      linarith
    linarith
  · refine Eventually.of_forall fun y => ?_
    exact ((Kr_continuous.comp (continuous_const.sub continuous_id)).mul continuous_const).continuousAt

open Classical in
/-- the map to path space -/
noncomputable def toPath (g : Ω → ℝ) (hg : Measurable g) (ω : Ω) : Path :=
  if h : Good g ω then Path.mk (pf g ω) (pf_continuous hg h) else 0

lemma toPath_good (hg : Measurable g) {ω : Ω} (h : Good g ω) (x : ℂ) : toPath g hg ω x = pf g ω x := by
  rw [toPath, dif_pos h]; rfl

lemma toPath_vadd (hg : Measurable g) (x : ℂ) (ω : Ω) : toPath g hg (x +ᵥ ω) = x +ᵥ toPath g hg ω := by
  by_cases h : Good g ω
  · refine Path.ext fun z => ?_
    rw [toPath_good hg (good_shift hg h x), Path.vadd_apply, toPath_good hg h, pf_shift]
  · have h' : ¬ Good g (x +ᵥ ω) := fun h1 => h ((good_iff hg x ω).1 h1)
    rw [toPath, toPath, dif_neg h, dif_neg h']; rfl

lemma toPath_measurable (hg : Measurable g) : Measurable (toPath g hg) := by
  classical
  have hm : StronglyMeasurable fun z : Ω × ℂ => g (z.2 +ᵥ z.1) :=
    (hg.comp (MeasurableVAdd₂.measurable_vadd.comp measurable_swap)).stronglyMeasurable
  have h1 : MeasurableSet {ω | Good g ω} :=
    measurableSet_integrable (μ := (volume : Measure ℂ)) (f := fun ω y => Wt y * g (y +ᵥ ω))
      ((Wt_continuous.measurable.comp measurable_snd).stronglyMeasurable.mul hm)
  refine Path.measurable_iff.2 fun x => ?_
  have h2 : (fun ω => toPath g hg ω x) = {ω | Good g ω}.indicator fun ω => pf g ω x := by
    funext ω
    by_cases h : Good g ω
    · rw [Set.indicator_of_mem h, toPath_good hg h]
    · rw [Set.indicator_of_notMem h, toPath, dif_neg h]; rfl
  rw [h2]
  refine Measurable.indicator ?_ h1
  refine StronglyMeasurable.measurable ?_
  exact StronglyMeasurable.integral_prod_right (f := fun ω y => Kr (y - x) * g (y +ᵥ ω))
    (((Kr_continuous.measurable.comp (measurable_snd.sub_const x))).stronglyMeasurable.mul hm)

variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

lemma ae_good (hg : Integrable g P) : ∀ᵐ ω ∂P, Good g ω := by
  have h := orbit_integrable (P := P) (ν := volume) (w := fun y => (Wt y : ℂ)) (g := fun ω => (g ω : ℂ))
    Wt_integrable.ofReal hg.ofReal
  filter_upwards [h.prod_left_ae] with ω h1
  have h2 := h1.re
  refine h2.congr (Eventually.of_forall fun y => ?_)
  simp only [RCLike.re_eq_complex_re]
  rw [← ofReal_mul, ofReal_re]

variable {f : Ω → ℝ}

/-- finite elastic energy, in the form `∫ (1+|k|²)⁴ dF < ∞` -/
def Elastic (hf : MemLp f 4 P) : Prop :=
  MemLp (fun k : ℂ => (((1 + ‖k‖ ^ 2) ^ 2 : ℝ) : ℂ)) 2 ((R2 P).spec (incl P (toL4 hf)))

/-- **Path model.** A field with finite elastic energy factors through path space. -/
theorem path_model (hf : MemLp f 4 P) (hL : Elastic hf) : ∃ Φ : Ω → Path, Measurable Φ ∧
    (∀ (x : ℂ) (ω : Ω), Φ (x +ᵥ ω) = x +ᵥ Φ ω) ∧ ∀ᵐ ω ∂P, f ω = Path.f₀ (Φ ω) := by
  let F := incl P (toL4 hf)
  let ψ : Lp ℂ 2 P := (R2 P).sp F fun k : ℂ => (((1 + ‖k‖ ^ 2) ^ 2 : ℝ) : ℂ)
  have hK : Integrable fun y => (Kr y : ℂ) := Kr_integrable.ofReal
  have h1 : (R2 P).op volume (fun y => (Kr y : ℂ)) ψ = F := by
    rw [(R2 P).op_sp hK hL]
    have e : (fun k : ℂ => Rep.ft volume (fun y => (Kr y : ℂ)) k * (((1 + ‖k‖ ^ 2) ^ 2 : ℝ) : ℂ)) = fun _ => 1 := by
      funext k
      rw [Kr_ft, ← ofReal_mul, inv_mul_cancel₀ (by positivity), ofReal_one]
    rw [e, (R2 P).sp_one]
  let g : Ω → ℝ := fun ω => (ψ ω).re
  have hg : Measurable g := Complex.measurable_re.comp (Lp.stronglyMeasurable ψ).measurable
  have hψ : Integrable (ψ : Ω → ℂ) P := (Lp.memLp ψ).integrable (by norm_num)
  have hgi : Integrable g P := hψ.re
  refine ⟨toPath g hg, toPath_measurable hg, toPath_vadd hg, ?_⟩
  have h2 := op_coe (P := P) hK ψ
  rw [h1] at h2
  have h3 := (orbit_integrable (P := P) hK hψ).prod_left_ae
  filter_upwards [h2, incl_coe (toL4 hf), toL4_coe hf, ae_good hgi, h3] with ω g1 g2 g3 g4 g5
  rw [Path.f₀, toPath_good hg g4, pf]
  have g6 : (f ω : ℂ) = ∫ y, (Kr y : ℂ) * ψ (y +ᵥ ω) := by rw [← g1, g2, g3]
  have g7 := congrArg Complex.re g6
  rw [ofReal_re] at g7
  rw [g7]
  refine (integral_re g5).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul, sub_zero]
  rfl

end model
end Dodecagonal
