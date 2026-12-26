import Dodecagonal.Reduce
import Dodecagonal.Equi

/-! # Theorem 1.1: dodecagonal quasicrystals are the ground states in the sharp limit -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex Flow
open scoped ENNReal InnerProductSpace

/-- the integrand of the energy -/
noncomputable def eh (r s : ℝ) : ℝ := r * s ^ 2 - s ^ 3 + s ^ 4
lemma eh_continuous (r : ℝ) : Continuous (eh r) := by unfold eh; fun_prop

/-- phases as a point of the torus -/
noncomputable def homT (l : UnitAddTorus (Fin 4)) : IV →+ Real.Angle := homOf (b := fun _ => 0) l

lemma homT_surj (h : IV →+ Real.Angle) : ∃ l, homT l = h := homOf_surj (fun _ => 0) h

/-- the characters of the torus which occur in `Ψ` -/
noncomputable def chD (i : Fin 24) : C(UnitAddTorus (Fin 4), ℂ) := UnitAddTorus.mFourier (vecZ (Dvec i))

lemma Psi_eq (w : ℂ) (l : UnitAddTorus (Fin 4)) (x : ℂ) : Psi w (homT l) x
    = ∑ i, (cexp ((⟪w * Dc i, x⟫_ℝ : ℂ) * I) * chD i l).re := by
  let L : Flow (gens w) := l
  have h1 : qcField 1 w (x +ᵥ L) = Psi w (homT l) x := (qcField_vadd 1 w L x).trans (one_mul _)
  have h2 : (qcField 1 w (x +ᵥ L) : ℂ) = ∑ i, ((1:ℝ) : ℂ) * (cexp ((⟪kv (gens w) (vecZ (Dvec i)), x⟫_ℝ : ℂ) * I) * ch (vecZ (Dvec i)) L) :=
    (qcT 1).f_vadd (gens w) x L
  have h3 := congrArg Complex.re h2
  rw [Complex.ofReal_re, Complex.re_sum, h1] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_ofReal_mul, one_mul, kv_vecZ]; rfl

lemma Psi_jcont : Continuous fun p : (Circle × UnitAddTorus (Fin 4)) × ℂ => Psi (p.1.1 : ℂ) (homT p.1.2) p.2 := by
  have e : (fun p : (Circle × UnitAddTorus (Fin 4)) × ℂ => Psi (p.1.1 : ℂ) (homT p.1.2) p.2)
      = fun p => ∑ i, (cexp ((⟪(p.1.1 : ℂ) * Dc i, p.2⟫_ℝ : ℂ) * I) * chD i p.1.2).re := funext fun p => Psi_eq _ _ _
  rw [e]
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous fun p : (Circle × UnitAddTorus (Fin 4)) × ℂ => (p.1.1 : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have h2 : Continuous fun p : (Circle × UnitAddTorus (Fin 4)) × ℂ => chD i p.1.2 :=
    (chD i).continuous.comp (continuous_snd.comp continuous_fst)
  have h3 : Continuous fun p : (Circle × UnitAddTorus (Fin 4)) × ℂ => (⟪(p.1.1 : ℂ) * Dc i, p.2⟫_ℝ : ℂ) :=
    Complex.continuous_ofReal.comp ((h1.mul continuous_const).inner continuous_snd)
  exact Complex.continuous_re.comp ((Complex.continuous_exp.comp (h3.mul continuous_const)).mul h2)

lemma Psi_continuous (w : ℂ) (l : IV →+ Real.Angle) : Continuous (Psi w l) := by
  obtain ⟨l, rfl⟩ := homT_surj l
  rw [funext fun x => Psi_eq w l x]
  refine continuous_finsetSum _ fun i _ => ?_
  have h3 : Continuous fun x : ℂ => (⟪w * Dc i, x⟫_ℝ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
  exact Complex.continuous_re.comp ((Complex.continuous_exp.comp (h3.mul continuous_const)).mul continuous_const)

/-- the parametrization of the quasicrystals of amplitude `t` -/
noncomputable def qcPath (t : ℝ) (p : Circle × UnitAddTorus (Fin 4)) : Path :=
  Path.mk (fun x => t * Psi (p.1 : ℂ) (homT p.2) x) (continuous_const.mul (Psi_continuous _ _))

lemma qcPath_continuous (t : ℝ) : Continuous (qcPath t) := by
  let F : C((Circle × UnitAddTorus (Fin 4)) × ℂ, ℝ) := ⟨fun p => t * Psi (p.1.1 : ℂ) (homT p.1.2) p.2, continuous_const.mul Psi_jcont⟩
  exact F.curry.continuous

/-- The set of all dodecagonal quasicrystals of amplitude `t`, a compact set of functions. -/
noncomputable def QCset (t : ℝ) : Set Path := Set.range (qcPath t)

lemma QCset_compact (t : ℝ) : IsCompact (QCset t) := isCompact_range (qcPath_continuous t)
lemma QCset_meas (t : ℝ) : MeasurableSet (QCset t) := (QCset_compact t).isClosed.measurableSet

lemma mem_QCset {t : ℝ} {g : Path} : g ∈ QCset t ↔ ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ l : IV →+ Real.Angle, ∀ x, g x = t * Psi w l x := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, Circle.norm_coe _, homT p.2, fun x => rfl⟩
  · rintro ⟨w, hw, l, h⟩
    obtain ⟨l, rfl⟩ := homT_surj l
    refine ⟨(⟨w, by rw [Submonoid.unitSphere, Submonoid.mem_mk]; simpa using hw⟩, l), Path.ext fun x => (h x).symm⟩

/-- A sample function is (almost everywhere equal to) a dodecagonal quasicrystal of amplitude `t`. -/
def IsQCSample (t : ℝ) (φ : ℂ → ℝ) : Prop :=
  ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ l : IV →+ Real.Angle, ∀ᵐ x : ℂ, φ x = t * Psi w l x

lemma isQCSample_path {t : ℝ} {g : Path} : IsQCSample t (fun x => g x) ↔ g ∈ QCset t := by
  rw [mem_QCset]
  refine exists_congr fun w => and_congr_right fun _ => exists_congr fun l => ⟨fun h => ?_, fun h => Eventually.of_forall h⟩
  have hc : Continuous fun x : ℂ => g x := map_continuous g
  exact congrFun (Continuous.ae_eq_iff_eq volume hc (continuous_const.mul (Psi_continuous w l)) |>.1 h)

/-- mean energy density of a quasicrystal as a spatial average -/
lemma qc_savg (r t : ℝ) {g : Path} (hg : g ∈ QCset t) :
    Tendsto (fun R => ∫ x, (eh r (g x) : ℂ) ∂(gam R)) atTop (𝓝 ((r * (24 * t ^ 2) - 192 * t ^ 3 + 3384 * t ^ 4 : ℝ) : ℂ)) := by
  obtain ⟨w, hw, l, h⟩ := mem_QCset.1 hg
  obtain ⟨l, rfl⟩ := homT_surj l
  have hc : Continuous fun m : UnitAddTorus (Fin 4) => ((eh r (qcField t w m) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((eh_continuous r).comp ((qcT t).f_continuous (gens w)))
  have h1 := Flow.tendsto_savg (b := gens w) (gens_indep (norm_ne_zero_iff.1 (by rw [hw]; norm_num))) l ⟨_, hc⟩
  have e1 : tavg (gens w) ⟨_, hc⟩ = ((r * (24 * t ^ 2) - 192 * t ^ 3 + 3384 * t ^ 4 : ℝ) : ℂ) := by
    have e2 : tavg (gens w) ⟨_, hc⟩ = ((energyF (haar (gens w)) r (qcField t w) : ℝ) : ℂ) := integral_complex_ofReal
    rw [e2, energyF_eq (qc_memLp t w), qc_mean2, qc_mean3, qc_mean4]
  rw [e1] at h1
  refine h1.congr fun R => ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [h x]
  exact congrArg (fun s : ℝ => (eh r s : ℂ)) (qcField_vadd t w l x)

lemma qc_bound (r t : ℝ) : ∃ C : ℝ, ∀ g ∈ QCset t, ∀ x, |eh r (g x)| ≤ C := by
  have hb : ∀ g ∈ QCset t, ∀ x, |g x| ≤ |t| * 24 := by
    intro g hg x
    obtain ⟨w, hw, l, h⟩ := mem_QCset.1 hg
    rw [h, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin 24, (1:ℝ) := Finset.sum_le_sum fun i _ => ?_
      _ = 24 := by simp
    generalize ((⟪w * Dc i, x⟫_ℝ : ℝ) : Real.Angle) + l (Dvec i) = θ
    induction θ using Real.Angle.induction_on with
    | _ y => rw [Real.Angle.cos_coe]; exact Real.abs_cos_le_one y
  refine ⟨|r| * (|t| * 24) ^ 2 + (|t| * 24) ^ 3 + (|t| * 24) ^ 4, fun g hg x => ?_⟩
  have h := hb g hg x
  have h0 := abs_nonneg (g x)
  calc |eh r (g x)| ≤ |r| * |g x| ^ 2 + |g x| ^ 3 + |g x| ^ 4 := by
        rw [eh]
        refine (abs_add_le _ _).trans ?_
        refine add_le_add ((abs_sub _ _).trans ?_) (abs_pow _ _).le
        rw [abs_mul, abs_pow, abs_pow]
    _ ≤ _ := by gcongr

/-! ### Fields on path space -/
section path
variable {P : Measure Path} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Path P]

/-- the energy as the limit of spatial averages -/
lemma energy_of_savg (hf : MemLp Path.f₀ 4 P) (r c C : ℝ) (h : ∀ᵐ g ∂P, (∀ x, |eh r (g x)| ≤ C) ∧
    Tendsto (fun R => ∫ x, (eh r (g x) : ℂ) ∂(gam R)) atTop (𝓝 (c : ℂ))) : energyF P r Path.f₀ = c := by
  have hi : Integrable (fun g : Path => (eh r (Path.f₀ g) : ℂ)) P :=
    ((((int2 hf).const_mul r).sub (int3 hf)).add (int4 hf)).ofReal
  have h1 : ∀ R : ℝ, ∫ g, ∫ x, (eh r (g x) : ℂ) ∂(gam R) ∂P = ((energyF P r Path.f₀ : ℝ) : ℂ) := by
    intro R
    have h2 := setIntegral_avg (P := P) MeasurableSet.univ (fun x => by simp) hi (gam R)
    rw [Measure.restrict_univ] at h2
    refine Eq.trans ?_ (h2.trans integral_complex_ofReal)
    refine integral_congr_ae (Eventually.of_forall fun g => integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp only [Path.f₀_vadd]
  have h3 : Tendsto (fun R : ℝ => ∫ g, ∫ x, (eh r (g x) : ℂ) ∂(gam R) ∂P) atTop (𝓝 (∫ _g, (c : ℂ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) (Eventually.of_forall fun R => ?_)
      (Eventually.of_forall fun R => ?_) (integrable_const _) (h.mono fun g hg => hg.2)
    · have hm : StronglyMeasurable fun z : ℂ × Path => (eh r (Path.f₀ (z.1 +ᵥ z.2)) : ℂ) :=
        (Complex.measurable_ofReal.comp ((eh_continuous r).measurable.comp
          (Path.f₀_continuous.measurable.comp MeasurableVAdd₂.measurable_vadd))).stronglyMeasurable
      have h4 := hm.integral_prod_left' (μ := gam R)
      simp only [Path.f₀_vadd] at h4
      exact h4.aestronglyMeasurable
    · filter_upwards [h] with g hg
      have := norm_integral_le_of_norm_le_const (μ := gam R) (C := C) (f := fun x => (eh r (g x) : ℂ))
        (Eventually.of_forall fun x => by rw [Complex.norm_real]; exact hg.1 x)
      simpa using this
  simp only [h1] at h3
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  rw [integral_const, probReal_univ, one_smul] at h4
  exact_mod_cast h4.symm

/-- in the components, quasicrystal fields are carried by the set of quasicrystals -/
lemma qcField_null {t : ℝ} (h : IsQCField P t Path.f₀) : ∀ᵐ g ∂P, g ∈ QCset t := by
  obtain ⟨w, hw, h1⟩ := h.samples
  filter_upwards [h1] with g ⟨l, hl⟩
  rw [← isQCSample_path]
  refine ⟨w, hw, l, ?_⟩
  filter_upwards [hl] with x hx
  rw [← hx, Path.f₀_vadd]

variable (hf : MemLp Path.f₀ 4 P) (hs : SharpField P Path.f₀)
include hf hs

lemma comps : ∀ᵐ g ∂P, ErgodicVAdd ℂ Path (comp P g) ∧ MemLp Path.f₀ 4 (comp P g) ∧ SharpField (comp P g) Path.f₀ := by
  filter_upwards [comp_ergodic (P := P), comp_memLp Path.f₀_continuous.measurable hf,
    comp_sharp Path.f₀_continuous.measurable hf hs] with g h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma path_lower_a {t : ℝ} (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) : eOf t ≤ energyF P (rOf t) Path.f₀ := by
  obtain ⟨h1, h2⟩ := comp_energy hf (rOf t)
  rw [← h2]
  have h3 : ∫ _g, eOf t ∂P = eOf t := by simp
  rw [← h3]
  refine integral_mono_ae (integrable_const _) h1 ?_
  filter_upwards [comps hf hs] with g ⟨g1, g2, g3⟩
  exact ergodic_lower g2 g3 h4 h5

lemma path_lower_b : 0 ≤ energyF P (16 / 141) Path.f₀ := by
  obtain ⟨h1, h2⟩ := comp_energy hf (16 / 141)
  rw [← h2]
  refine integral_nonneg_of_ae ?_
  filter_upwards [comps hf hs] with g ⟨g1, g2, g3⟩
  have := ergodic_lower_c g2 g3 (16 / 141)
  simpa using this

lemma path_eq_a {t : ℝ} (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) :
    energyF P (rOf t) Path.f₀ = eOf t ↔ ∀ᵐ g ∂P, g ∈ QCset t := by
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := comp_energy hf (rOf t)
    have h3 : ∫ g, (energyF (comp P g) (rOf t) Path.f₀ - eOf t) ∂P = 0 := by
      rw [integral_sub h1 (integrable_const _), h2, he]; simp
    have h6 : 0 ≤ᵐ[P] fun g => energyF (comp P g) (rOf t) Path.f₀ - eOf t := by
      filter_upwards [comps hf hs] with g ⟨g1, g2, g3⟩
      exact sub_nonneg.2 (ergodic_lower g2 g3 h4 h5)
    have h7 := (integral_eq_zero_iff_of_nonneg_ae h6 (h1.sub (integrable_const _))).1 h3
    refine null_of_comp (QCset_meas t).compl ?_
    filter_upwards [h7, comps hf hs] with g g0 ⟨g1, g2, g3⟩
    exact qcField_null ((ergodic_min_a g2 g3 h4 h5).1 (sub_eq_zero.1 g0))
  · intro h
    obtain ⟨C, hC⟩ := qc_bound (rOf t) t
    have h1 := energy_of_savg hf (rOf t) _ C (h.mono fun g hg => ⟨hC g hg, qc_savg (rOf t) t hg⟩)
    rw [h1, rOf, eOf]; ring

lemma path_eq_b : energyF P (16 / 141) Path.f₀ = 0 ↔ ∀ᵐ g ∂P, g = 0 ∨ g ∈ QCset (4 / 141) := by
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := comp_energy hf (16 / 141)
    rw [he] at h2
    have h6 : 0 ≤ᵐ[P] fun g => energyF (comp P g) (16 / 141) Path.f₀ := by
      filter_upwards [comps hf hs] with g ⟨g1, g2, g3⟩
      have := ergodic_lower_c g2 g3 (16 / 141)
      simpa using this
    have h7 := (integral_eq_zero_iff_of_nonneg_ae h6 h1).1 h2
    have hm : MeasurableSet ({0} ∪ QCset (4 / 141) : Set Path) := (measurableSet_singleton _).union (QCset_meas _)
    refine null_of_comp hm.compl ?_
    filter_upwards [h7, comps hf hs] with g g0 ⟨g1, g2, g3⟩
    have key : ∀ᵐ g' ∂(comp P g), g' ∈ ({0} ∪ QCset (4 / 141) : Set Path) := by
      rcases (ergodic_min_b g2 g3).1 g0 with k | k
      · filter_upwards [ae_orbit k] with g' hg'
        left
        have hc : Continuous fun x : ℂ => g' x := map_continuous g'
        have h8 := (Continuous.ae_eq_iff_eq volume hc (continuous_const (y := (0:ℝ)))).1 (by
          filter_upwards [hg'] with x hx; rw [← Path.f₀_vadd]; exact hx)
        exact Path.ext fun x => congrFun h8 x
      · filter_upwards [qcField_null k] with g' hg' using Or.inr hg'
    exact key
  · intro h
    obtain ⟨C, hC⟩ := qc_bound (16 / 141) (4 / 141)
    refine energy_of_savg hf (16 / 141) 0 (max C 0) (h.mono fun g hg => ?_)
    rcases hg with rfl | hg
    · refine ⟨fun x => by simp [eh, Path.zero_apply], ?_⟩
      simp [eh, Path.zero_apply]
    · refine ⟨fun x => (hC g hg x).trans (le_max_left _ _), ?_⟩
      have := qc_savg (16 / 141) (4 / 141) hg
      norm_num at this ⊢
      exact this

end path

/-! ### Theorem 1.1 -/
section thm
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

/-- the path model of a sharp field -/
lemma sharp_model (hf : MemLp f 4 P) (hs : SharpField P f) : ∃ P' : Measure Path, IsProbabilityMeasure P' ∧
    VAddInvariantMeasure ℂ Path P' ∧ MemLp Path.f₀ 4 P' ∧ SharpField P' Path.f₀ ∧
    (∀ r, energyF P' r Path.f₀ = energyF P r f) ∧
    ∀ B : Set Path, MeasurableSet B → ((∀ᵐ g ∂P', g ∈ B) ↔ ∀ᵐ ω ∂P, ∃ g ∈ B, ∀ᵐ x : ℂ, f (x +ᵥ ω) = g x) := by
  obtain ⟨Φ, h1, h2, h3⟩ := path_model hf (sharp_elastic hf hs)
  have hm := Path.f₀_continuous.measurable
  refine ⟨P.map Φ, map_prob h1, map_inv h1 h2, map_memLp h1 hm h3 hf, (map_sharp h1 h2 hm h3).2 hs,
    map_energy h1 hm h3, fun B hB => ?_⟩
  refine (ae_map_iff (p := fun g => g ∈ B) h1.aemeasurable hB).trans ?_
  have h4 : ∀ᵐ ω ∂P, ∀ᵐ x : ℂ, f (x +ᵥ ω) = Φ ω x := by
    filter_upwards [ae_orbit h3] with ω hω
    filter_upwards [hω] with x hx
    rw [hx, h2, Path.f₀_vadd]
  refine eventually_congr ?_
  filter_upwards [h4] with ω hω
  constructor
  · intro h; exact ⟨Φ ω, h, hω⟩
  · rintro ⟨g, hg, h5⟩
    have h6 : (fun x : ℂ => Φ ω x) =ᵐ[volume] fun x => g x := by
      filter_upwards [hω, h5] with x k1 k2; rw [← k1, k2]
    have h7 := (Continuous.ae_eq_iff_eq volume (map_continuous (Φ ω)) (map_continuous g)).1 h6
    have h8 : Φ ω = g := Path.ext fun x => congrFun h7 x
    rw [h8]; exact hg

lemma isQCSample_iff {t : ℝ} {φ : ℂ → ℝ} : IsQCSample t φ ↔ ∃ g ∈ QCset t, ∀ᵐ x : ℂ, φ x = g x := by
  constructor
  · rintro ⟨w, hw, l, h⟩
    exact ⟨Path.mk _ (continuous_const.mul (Psi_continuous w l)), mem_QCset.2 ⟨w, hw, l, fun x => rfl⟩, h⟩
  · rintro ⟨g, hg, h⟩
    obtain ⟨w, hw, l, h1⟩ := mem_QCset.1 hg
    refine ⟨w, hw, l, ?_⟩
    filter_upwards [h] with x hx; rw [hx, h1]

/-- **Theorem 1.1 (a).** Let `r = 12t - 282t²` with `4/141 < t ≤ 5/141`, that is `10/141 ≤ r < 16/141`. For
every stationary field with `Lφ = 0` we have `E_r(φ) ≥ e(r)`, with equality exactly if almost every sample
function is a dodecagonal quasicrystal `t Ψ_{θ,λ}`. -/
theorem theorem_1_1_a (hf : MemLp f 4 P) (hs : SharpField P f) {t : ℝ} (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) :
    eOf t ≤ energyF P (rOf t) f ∧
      (energyF P (rOf t) f = eOf t ↔ ∀ᵐ ω ∂P, IsQCSample t fun x => f (x +ᵥ ω)) := by
  obtain ⟨P', i1, i2, h1, h2, h3, h6⟩ := sharp_model hf hs
  rw [← h3]
  refine ⟨path_lower_a h1 h2 h4 h5, (path_eq_a h1 h2 h4 h5).trans ((h6 _ (QCset_meas t)).trans ?_)⟩
  exact eventually_congr (Eventually.of_forall fun ω => isQCSample_iff.symm)

/-- **Theorem 1.1 (b).** At `r = 16/141` the minimum is `0`; the minimizers are the fields whose sample functions
are almost surely `0` or a dodecagonal quasicrystal of amplitude `4/141`. -/
theorem theorem_1_1_b (hf : MemLp f 4 P) (hs : SharpField P f) :
    0 ≤ energyF P (16 / 141) f ∧ (energyF P (16 / 141) f = 0 ↔
      ∀ᵐ ω ∂P, (∀ᵐ x : ℂ, f (x +ᵥ ω) = 0) ∨ IsQCSample (4 / 141) fun x => f (x +ᵥ ω)) := by
  obtain ⟨P', i1, i2, h1, h2, h3, h6⟩ := sharp_model hf hs
  rw [← h3]
  have hm : MeasurableSet ({0} ∪ QCset (4 / 141) : Set Path) := (measurableSet_singleton _).union (QCset_meas _)
  refine ⟨path_lower_b h1 h2, (path_eq_b h1 h2).trans ((h6 _ hm).trans ?_)⟩
  refine eventually_congr (Eventually.of_forall fun ω => ?_)
  rw [isQCSample_iff]
  constructor
  · rintro ⟨g, hg | hg, h⟩
    · left; rw [Set.mem_singleton_iff] at hg; subst hg; exact h
    · right; exact ⟨g, hg, h⟩
  · rintro (h | ⟨g, hg, h⟩)
    · exact ⟨0, Or.inl rfl, h⟩
    · exact ⟨g, Or.inr hg, h⟩

/-- **Theorem 1.1 (c).** For `r > 16/141` the only minimizer is `φ = 0`. -/
theorem theorem_1_1_c (hf : MemLp f 4 P) (hs : SharpField P f) {r : ℝ} (hr : 16 / 141 < r) :
    0 ≤ energyF P r f ∧ (energyF P r f = 0 ↔ f =ᵐ[P] 0) := by
  have h1 := (theorem_1_1_b hf hs).1
  have h2 : energyF P r f = energyF P (16 / 141) f + (r - 16 / 141) * ∫ ω, f ω ^ 2 ∂P := by
    rw [energyF_eq hf, energyF_eq hf]; ring
  have h3 : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h4 : 0 < r - 16 / 141 := by linarith
  refine ⟨by rw [h2]; positivity, fun h => ?_, fun h => ?_⟩
  · rw [h2] at h
    have h5 : ∫ ω, f ω ^ 2 ∂P = 0 := by
      have := mul_nonneg h4.le h3
      have h6 : (r - 16 / 141) * ∫ ω, f ω ^ 2 ∂P = 0 := by linarith
      exact (mul_eq_zero.1 h6).resolve_left h4.ne'
    have h7 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (f ω)) (int2 hf)).1 h5
    filter_upwards [h7] with ω h; simpa using h
  · rw [energyF, integral_congr_ae (g := fun _ => 0)]
    · simp
    · filter_upwards [h] with ω h; simp [h]

/-- **Theorem 1.1, existence.** The quasicrystal `tΨ_{θ,λ}` with uniformly distributed `λ` is an ergodic
stationary field with `Lφ = 0`; its sample functions are the functions `tΨ_{θ,λ}` and its energy is `e(r)`. -/
theorem theorem_1_1_existence (t : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    ErgodicVAdd ℂ (Flow (gens w)) (haar (gens w)) ∧ MemLp (qcField t w) 4 (haar (gens w)) ∧
    SharpField (haar (gens w)) (qcField t w) ∧ energyF (haar (gens w)) (rOf t) (qcField t w) = eOf t ∧
    ∀ (l : Flow (gens w)) (x : ℂ), qcField t w (x +ᵥ l) = t * Psi w (homOf l) x :=
  ⟨qc_ergodic hw, qc_memLp t w, qc_sharp t hw, qc_energy t w, qcField_vadd t w⟩

/-- **Theorem 1.1 (a), ergodic minimizers**: exactly the dodecagonal quasicrystals of amplitude `t` with fixed
`θ` and uniformly distributed `λ`. -/
theorem theorem_1_1_a_ergodic [ErgodicVAdd ℂ Ω P] (hf : MemLp f 4 P) (hs : SharpField P f) {t : ℝ}
    (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) : energyF P (rOf t) f = eOf t ↔ IsQCField P t f :=
  ergodic_min_a hf hs h4 h5

/-- **Theorem 1.1 (b), ergodic minimizers.** -/
theorem theorem_1_1_b_ergodic [ErgodicVAdd ℂ Ω P] (hf : MemLp f 4 P) (hs : SharpField P f) :
    energyF P (16 / 141) f = 0 ↔ (f =ᵐ[P] 0 ∨ IsQCField P (4 / 141) f) := ergodic_min_b hf hs

end thm

/-- `t(r)`: for `10/141 ≤ r ≤ 16/141` the larger root of `r = 12t - 282t²`. -/
noncomputable def tOf (r : ℝ) : ℝ := (6 + √(36 - 282 * r)) / 282

lemma rOf_tOf {r : ℝ} (h : r ≤ 6 / 47) : rOf (tOf r) = r := by
  have h1 : √(36 - 282 * r) ^ 2 = 36 - 282 * r := Real.sq_sqrt (by linarith)
  rw [rOf, tOf]; nlinarith

lemma tOf_mem {r : ℝ} (h1 : 10 / 141 ≤ r) (h2 : r < 16 / 141) : 4 / 141 < tOf r ∧ tOf r ≤ 5 / 141 := by
  have h3 : 2 < √(36 - 282 * r) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have h4 : √(36 - 282 * r) ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  constructor <;> rw [tOf] <;> linarith

lemma eOf_neg {t : ℝ} (h : 4 / 141 < t) : eOf t < 0 := by
  have : 0 < t := by linarith
  unfold eOf; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

end Dodecagonal
