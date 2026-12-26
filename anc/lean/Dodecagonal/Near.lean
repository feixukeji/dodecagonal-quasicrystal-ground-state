import Dodecagonal.Four
import Dodecagonal.OpCoe
import Dodecagonal.SpLimit
import Dodecagonal.IdealEst

/-! # Smooth fields in `L²`, reproducing kernels -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped SchwartzMap InnerProductSpace ENNReal

section cls
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- the class of a smooth field in `L²` -/
noncomputable def cl : smAlg Ω →ₗ[ℂ] Lp ℂ 2 P where
  toFun f := (smAlg.memLp f 2).toLp f.1
  map_add' f g := MemLp.toLp_add _ _
  map_smul' c f := MemLp.toLp_const_smul c _

variable {P}
lemma cl_coe (f : smAlg Ω) : cl P f =ᵐ[P] f.1 := MemLp.coeFn_toLp (smAlg.memLp f 2)

/-- the complex conjugate -/
noncomputable def cj (f : smAlg Ω) : smAlg Ω := ⟨fun ω => (starRingEnd ℂ) (f.1 ω), f.2.conj⟩

lemma inner_cl (f g : smAlg Ω) : ⟪cl P f, cl P g⟫_ℂ = meanL P (cj f * g) := by
  rw [inner2]
  refine integral_congr_ae ?_
  filter_upwards [cl_coe (P := P) f, cl_coe (P := P) g] with ω h1 h2
  rw [h1, h2]; rfl
lemma n2_cl (f : smAlg Ω) : n2 P f = ‖cl P f‖ := by
  have h : ‖cl P f‖ ^ 2 = ∫ ω, ‖f.1 ω‖ ^ 2 ∂P := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner2, ← integral_re (𝕜 := ℂ)]
    · refine integral_congr_ae ?_
      filter_upwards [cl_coe (P := P) f] with ω h1
      rw [h1, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_re _
    · have h2 := (cj f * f : smAlg Ω).2.integrable (P := P)
      refine h2.congr ?_
      filter_upwards [cl_coe (P := P) f] with ω h1
      rw [h1]; rfl
  rw [n2, ← h, Real.sqrt_sq (norm_nonneg _)]

lemma smAlg.bm (f : smAlg Ω) : ∃ B, Bm B f.1 := by
  obtain ⟨C, hC⟩ := f.2.bound
  exact ⟨C, f.2.meas, hC⟩

lemma U_cl (x : ℂ) (f : smAlg Ω) : (R2 P).U x (cl P f) =ᵐ[P] fun ω => f.1 (x +ᵥ ω) := by
  filter_upwards [R2_coe x (cl P f), ae_shift P x (cl_coe (P := P) f)] with ω h1 h2
  rw [h1, h2]

/-- the derivative of a smooth field, as a field -/
noncomputable def dvs (v : ℂ) (f : smAlg Ω) : smAlg Ω := ⟨dv v f.1, f.2.dv v⟩

lemma line_at (f : smAlg Ω) (v : ℂ) (ω : Ω) (s : ℝ) : HasDerivAt (fun t : ℝ => f.1 ((t • v) +ᵥ ω)) (dv v f.1 ((s • v) +ᵥ ω)) s := by
  have h1 := f.2.line v ((s • v) +ᵥ ω)
  have h2 : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
  have h1' : HasDerivAt (fun t : ℝ => f.1 ((t • v) +ᵥ ((s • v) +ᵥ ω))) (dv v f.1 ((s • v) +ᵥ ω)) ((fun t : ℝ => t - s) s) := by
    simp only [sub_self]; exact h1
  have h3 := HasDerivAt.scomp (h := fun t : ℝ => t - s) s h1' h2
  rw [one_smul] at h3
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [Function.comp, vadd_vadd]
  rw [← add_smul, sub_add_cancel]

lemma line_taylor (f : smAlg Ω) (v : ℂ) : ∃ C, 0 ≤ C ∧ ∀ ω (t : ℝ), ‖f.1 ((t • v) +ᵥ ω) - f.1 ω - t • dv v f.1 ω‖ ≤ C * t ^ 2 := by
  obtain ⟨C, hC⟩ := ((f.2.dv v).dv v).bound
  have hC0 : ∀ ω : Ω, 0 ≤ C := fun ω => (norm_nonneg _).trans (hC ω)
  have h1 : ∀ ω (s t : ℝ), ‖dv v f.1 ((t • v) +ᵥ ω) - dv v f.1 ((s • v) +ᵥ ω)‖ ≤ C * ‖t - s‖ := fun ω s t =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (fun x _ => (line_at (dvs v f) v ω x).hasDerivWithinAt) (fun x _ => hC _) convex_univ (mem_univ _) (mem_univ _)
  refine ⟨|C|, abs_nonneg _, fun ω t => ?_⟩
  have h2 : ∀ x ∈ uIcc 0 t, HasDerivWithinAt (fun s : ℝ => f.1 ((s • v) +ᵥ ω) - s • dv v f.1 ω) (dv v f.1 ((x • v) +ᵥ ω) - (1 : ℝ) • dv v f.1 ω) (uIcc 0 t) x := fun x _ =>
    ((line_at f v ω x).sub ((hasDerivAt_id x).smul_const _)).hasDerivWithinAt
  have h3 : ∀ x ∈ uIcc 0 t, ‖dv v f.1 ((x • v) +ᵥ ω) - (1 : ℝ) • dv v f.1 ω‖ ≤ |C| * |t| := fun x hx => by
    have := h1 ω 0 x
    rw [zero_smul, zero_vadd, sub_zero] at this
    rw [one_smul]
    refine this.trans (mul_le_mul (le_abs_self _) ?_ (norm_nonneg _) (abs_nonneg _))
    rw [Real.norm_eq_abs]
    have := abs_sub_left_of_mem_uIcc hx
    simpa using this
  have h4 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h2 h3 (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  rw [zero_smul, zero_vadd, zero_smul, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at h4
  rwa [sub_right_comm]

theorem hasD_cl (f : smAlg Ω) (v : ℂ) : (R2 P).HasD v (cl P f) (cl P (dvs v f)) := by
  obtain ⟨C, hC, h⟩ := line_taylor f v
  refine hasDerivAt_iff_isLittleO_nhds_zero.2 ?_
  simp only [zero_add]
  have h1 : (fun t : ℝ => (R2 P).U (t • v) (cl P f) - (R2 P).U ((0 : ℝ) • v) (cl P f) - t • cl P (dvs v f)) =O[𝓝 0] fun t : ℝ => t ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun t => ?_)
    rw [zero_smul, (R2 P).zero', Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    have := Lp.norm_le_of_ae_bound (p := 2) (μ := P) (f := (R2 P).U (t • v) (cl P f) - cl P f - t • cl P (dvs v f)) (C := C * t ^ 2) (by positivity) (by
      filter_upwards [Lp.coeFn_sub ((R2 P).U (t • v) (cl P f) - cl P f) (t • cl P (dvs v f)), Lp.coeFn_sub ((R2 P).U (t • v) (cl P f)) (cl P f), Lp.coeFn_smul t (cl P (dvs v f)),
        U_cl (P := P) (t • v) f, cl_coe (P := P) f, cl_coe (P := P) (dvs v f)] with ω h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6]
      exact h ω t)
    have h0 : (measureUnivNNReal P : ℝ) = 1 := by simp [measureUnivNNReal]
    rw [h0, Real.one_rpow, one_mul] at this
    exact this
  refine h1.trans_isLittleO ?_
  simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by norm_num)

/-! ### Multipliers -/

variable {f g : smAlg Ω} {n : ℂ → ℂ}
lemma dvs_sp (h : MemLp n 2 ((R2 P).spec (cl P f))) (e : cl P g = (R2 P).sp (cl P f) n) (v : ℂ) :
    MemLp (fun k => dsym v k * n k) 2 ((R2 P).spec (cl P f)) ∧ cl P (dvs v g) = (R2 P).sp (cl P f) fun k => dsym v k * n k := by
  have := hasD_cl (P := P) g v
  rw [e] at this
  exact Rep.HasD.sp (R2 P) h this

lemma derL_dvs (a b : ℂ) (f : smAlg Ω) : derL a b f = a • dvs 1 f + b • dvs I f := rfl
lemma derL_sp (h : MemLp n 2 ((R2 P).spec (cl P f))) (e : cl P g = (R2 P).sp (cl P f) n) (a b : ℂ) :
    MemLp (fun k => (a * dsym 1 k + b * dsym I k) * n k) 2 ((R2 P).spec (cl P f)) ∧ cl P (derL a b g) = (R2 P).sp (cl P f) fun k => (a * dsym 1 k + b * dsym I k) * n k := by
  obtain ⟨h1, e1⟩ := dvs_sp h e 1
  obtain ⟨h2, e2⟩ := dvs_sp h e I
  have e3 : (fun k => (a * dsym 1 k + b * dsym I k) * n k) = fun k => a * (dsym 1 k * n k) + b * (dsym I k * n k) := by funext k; ring
  rw [e3]
  refine ⟨(h1.const_mul a).add (h2.const_mul b), ?_⟩
  rw [(R2 P).sp_add (h1.const_mul a) (h2.const_mul b), (R2 P).sp_smul h1, (R2 P).sp_smul h2, derL_dvs, map_add, map_smul, map_smul, e1, e2]

lemma dsym_one (k : ℂ) : dsym 1 k = k.re * I := by simp [dsym, Complex.inner]
lemma dsym_I (k : ℂ) : dsym I k = k.im * I := by simp [dsym, Complex.inner]

theorem op_sp (F : Polynomial ℝ) (f : smAlg Ω) : MemLp (fun k => ((F.eval (‖k‖ ^ 2) : ℝ) : ℂ)) 2 ((R2 P).spec (cl P f)) ∧
    cl P ((fieldTr P).op F f) = (R2 P).sp (cl P f) fun k => ((F.eval (‖k‖ ^ 2) : ℝ) : ℂ) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, ofReal_add]
    refine ⟨hp.1.add hq.1, ?_⟩
    rw [DiffTr.op_add, map_add, hp.2, hq.2, (R2 P).sp_add hp.1 hq.1]
  | monomial n c =>
    induction n with
    | zero =>
      simp only [Polynomial.monomial_zero_left, Polynomial.eval_C]
      have h1 : MemLp (fun _ : ℂ => (1 : ℂ)) 2 ((R2 P).spec (cl P f)) := memLp_const 1
      have e : (fun _ : ℂ => (c : ℂ)) = fun _ => (c : ℂ) * 1 := by simp
      rw [e]
      refine ⟨h1.const_mul _, ?_⟩
      rw [DiffTr.op_C, map_smul, (R2 P).sp_smul h1, (R2 P).sp_one]
    | succ n ih =>
      have e' : (Polynomial.monomial (n + 1) c : Polynomial ℝ) = Polynomial.X * Polynomial.monomial n c := by rw [Polynomial.X_mul_monomial]
      rw [e', DiffTr.op_mul, DiffTr.op_X]
      obtain ⟨h1, e1⟩ := derL_sp ih.1 ih.2 (-I) (-1)
      obtain ⟨h2, e2⟩ := derL_sp h1 e1 (-I) 1
      have e3 : (fun k : ℂ => (((Polynomial.X * Polynomial.monomial n c : Polynomial ℝ).eval (‖k‖ ^ 2) : ℝ) : ℂ))
          = fun k => (-I * dsym 1 k + 1 * dsym I k) * ((-I * dsym 1 k + -1 * dsym I k) * (((Polynomial.monomial n c : Polynomial ℝ).eval (‖k‖ ^ 2) : ℝ) : ℂ)) := by
        funext k
        have hk : ((‖k‖ ^ 2 : ℝ) : ℂ) = (k.re : ℂ) ^ 2 + (k.im : ℂ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; push_cast; ring
        rw [Polynomial.eval_mul, Polynomial.eval_X, ofReal_mul, hk, dsym_one, dsym_I]
        linear_combination (-(k.re : ℂ) ^ 2 * (I ^ 2 - 1) + (k.im : ℂ) ^ 2) * (((Polynomial.monomial n c : Polynomial ℝ).eval (‖k‖ ^ 2) : ℝ) : ℂ) * I_sq
      rw [e3]
      exact ⟨h2, e2⟩

/-! ### Reproducing kernels -/

/-- the field is reproduced by the kernel of `m`; its spectrum lies in `{m = 1}` -/
def Rp (m : Cut0) (f : smAlg Ω) : Prop := ∀ ω, cv m.kr f.1 ω = f.1 ω

lemma cv_smul_add (κ κ' : 𝓢(ℂ, ℂ)) (a b : ℂ) {φ : Ω → ℂ} {B : ℝ} (h : Bm B φ) (ω : Ω) : cv (a • κ + b • κ') φ ω = a * cv κ φ ω + b * cv κ' φ ω := by
  rw [cv, cv, cv, ← integral_const_mul, ← integral_const_mul, ← integral_add ((cv_integrable κ h ω).const_mul a) ((cv_integrable κ' h ω).const_mul b)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul]; ring
lemma cv_add (κ : 𝓢(ℂ, ℂ)) {φ ψ : Ω → ℂ} {B B' : ℝ} (h : Bm B φ) (h' : Bm B' ψ) (ω : Ω) : cv κ (φ + ψ) ω = cv κ φ ω + cv κ ψ ω := by
  rw [cv, cv, cv, ← integral_add (cv_integrable κ h ω) (cv_integrable κ h' ω)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply]; ring
lemma cv_smul (κ : 𝓢(ℂ, ℂ)) (c : ℂ) (φ : Ω → ℂ) (ω : Ω) : cv κ (c • φ) ω = c * cv κ φ ω := by
  rw [cv, cv, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- the kernel of `a ∂₁ + b ∂₂` -/
noncomputable def dK (a b : ℂ) (κ : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) := a • dk 1 κ + b • dk I κ

/-- the average as a smooth field -/
noncomputable def cvs (κ : 𝓢(ℂ, ℂ)) {φ : Ω → ℂ} {B : ℝ} (h : Bm B φ) : smAlg Ω := ⟨cv κ φ, cv_sm κ h⟩

lemma derL_cv (κ : 𝓢(ℂ, ℂ)) {φ : Ω → ℂ} {B : ℝ} (h : Bm B φ) (a b : ℂ) : derL a b (cvs κ h) = cvs (dK a b κ) h := by
  apply Subtype.ext
  rw [derL_coe]
  funext ω
  change a * dv 1 (cv κ φ) ω + b * dv I (cv κ φ) ω = cv (dK a b κ) φ ω
  rw [dv_cv κ h, dv_cv κ h, dK, cv_smul_add _ _ _ _ h]

variable {m : Cut0}
lemma Rp.eq (h : Rp m f) {B : ℝ} (hB : Bm B f.1) : f = cvs m.kr hB := Subtype.ext (funext fun ω => (h ω).symm)
lemma Rp.derL (h : Rp m f) (a b : ℂ) : Rp m (Dodecagonal.derL a b f) := by
  obtain ⟨B, hB⟩ := smAlg.bm f
  intro ω
  have e : Dodecagonal.derL a b f = cvs (dK a b m.kr) hB := by conv_lhs => rw [h.eq hB, derL_cv]
  rw [e]
  change cv m.kr (cv (dK a b m.kr) f.1) ω = cv (dK a b m.kr) f.1 ω
  rw [Cut0.cv_comm _ _ hB, show cv m.kr f.1 = f.1 from funext h]
lemma Rp.add (h : Rp m f) (h' : Rp m g) : Rp m (f + g) := fun ω => by
  obtain ⟨B, hB⟩ := smAlg.bm f
  obtain ⟨B', hB'⟩ := smAlg.bm g
  change cv m.kr (f.1 + g.1) ω = f.1 ω + g.1 ω
  rw [cv_add _ hB hB', h, h']
lemma Rp.smul (h : Rp m f) (c : ℂ) : Rp m (c • f) := fun ω => by
  change cv m.kr (c • f.1) ω = c * f.1 ω
  rw [cv_smul, h]
lemma Rp.sub (h : Rp m f) (h' : Rp m g) : Rp m (f - g) := by
  have := h.add (h'.smul (-1))
  rwa [show f + (-1 : ℂ) • g = f - g by module] at this

/-- the kernels of the derivatives -/
noncomputable def jK (m : Cut0) (j k : ℕ) : 𝓢(ℂ, ℂ) := (dK (-I) 1)^[j] ((dK (-I) (-1))^[k] m.kr)
lemma Rp.jet (h : Rp m f) {B : ℝ} (hB : Bm B f.1) (j k : ℕ) : (fieldTr P).jet j k f = cvs (jK m j k) hB := by
  have h1 : ∀ (a b : ℂ) (n : ℕ) (κ : 𝓢(ℂ, ℂ)), (Dodecagonal.derL a b)^[n] (cvs κ hB) = cvs ((dK a b)^[n] κ) hB := by
    intro a b n
    induction n with
    | zero => intro κ; rfl
    | succ n ih => intro κ; rw [Function.iterate_succ_apply, derL_cv, ih, Function.iterate_succ_apply]
  rw [DiffTr.jet]
  change (Dodecagonal.derL (-I) 1)^[j] ((Dodecagonal.derL (-I) (-1))^[k] f) = _
  conv_lhs => rw [h.eq hB, h1, h1]
  rfl

lemma n2_cv_le (κ : 𝓢(ℂ, ℂ)) {B : ℝ} (hB : Bm B f.1) : n2 P (cvs κ hB) ≤ (∫ y, ‖κ y‖) * n2 P f := by
  rw [n2_cl, n2_cl]
  have e : cl P (cvs κ hB) = (R2 P).op volume κ (cl P f) := by
    apply Lp.ext
    have h1 := op_coe (P := P) (κ.integrable (μ := volume)) (cl P f)
    have h2 : ∀ᵐ ω ∂P, ∀ᵐ y ∂(volume : Measure ℂ), cl P f (y +ᵥ ω) = f.1 (y +ᵥ ω) := by
      have hm : MeasurableSet {x : ℂ × Ω | cl P f (x.1 +ᵥ x.2) = f.1 (x.1 +ᵥ x.2)} := by
        have hv : Measurable fun x : ℂ × Ω => x.1 +ᵥ x.2 := measurable_fst.vadd measurable_snd
        exact measurableSet_eq_fun ((Lp.stronglyMeasurable (cl P f)).measurable.comp hv) (f.2.meas.comp hv)
      exact (Measure.ae_ae_comm hm).1 (Eventually.of_forall fun y => ae_shift P y (cl_coe (P := P) f))
    filter_upwards [cl_coe (P := P) (cvs κ hB), h1, h2] with ω e1 e2 e3
    rw [e1, e2]
    exact integral_congr_ae (e3.mono fun y hy => by simp only [hy])
  rw [e]
  exact (R2 P).op_norm_le κ (cl P f)

/-- **band-limited fields are admissible** -/
theorem Rp.adm (h : Rp m f) {M : ℝ} (hM : ∀ ω, ‖f.1 ω‖ ≤ M) (ρ : ℝ) : Adm P (fun j k => ∫ y, ‖jK m j k y‖) M ρ f where
  l2 j k := by rw [h.jet ⟨f.2.meas, hM⟩]; exact n2_cv_le _ _
  l2' j k := by
    have h1 : Rp m (shellOp P ρ f) := ((h.derL _ _).derL _ _).sub (h.smul _)
    obtain ⟨B, hB⟩ := smAlg.bm (shellOp P ρ f)
    rw [h1.jet hB]; exact n2_cv_le _ _
  sup j k ω := by
    rw [h.jet ⟨f.2.meas, hM⟩, mul_comm]; exact cv_norm_le _ ⟨f.2.meas, hM⟩ ω

end cls
end Dodecagonal
