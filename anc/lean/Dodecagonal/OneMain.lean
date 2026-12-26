import Dodecagonal.Main
import Dodecagonal.OneField

/-! # Theorem 1.4: the phase diagram with one wavelength -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex Flow
open scoped ENNReal InnerProductSpace

/-! ### Path models and components -/
section general
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

/-- the path model of a field with finite elastic energy -/
lemma elastic_model (hf : MemLp f 4 P) (he : Elastic hf) : ∃ P' : Measure Path, IsProbabilityMeasure P' ∧
    VAddInvariantMeasure ℂ Path P' ∧ MemLp Path.f₀ 4 P' ∧ (∀ μ, IsSpectral P' Path.f₀ μ ↔ IsSpectral P f μ) ∧
    (∀ r, energyF P' r Path.f₀ = energyF P r f) ∧
    ∀ B : Set Path, MeasurableSet B → ((∀ᵐ g ∂P', g ∈ B) ↔ ∀ᵐ ω ∂P, ∃ g ∈ B, ∀ᵐ x : ℂ, f (x +ᵥ ω) = g x) := by
  obtain ⟨Φ, h1, h2, h3⟩ := path_model hf he
  have hm := Path.f₀_continuous.measurable
  refine ⟨P.map Φ, map_prob h1, map_inv h1 h2, map_memLp h1 hm h3 hf, fun μ => map_spectral h1 h2 hm h3,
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

lemma CircleField.sharp (h : CircleField P f) : SharpField P f := by
  obtain ⟨μ, h1, h2⟩ := h
  exact ⟨μ, h1, measure_mono_null (Set.compl_subset_compl.2 S1_subset) h2⟩

/-- a combination of averages whose symbol vanishes exactly on the unit circle -/
noncomputable def annih1 (f : Ω → ℝ) (ω : Ω) : ℂ := gavg (√2) f ω - (gA : ℝ) * gavg 1 f ω

noncomputable def annS1 (k : ℂ) : ℝ := Real.exp (-(‖k‖ ^ 2 / 2)) * (Real.exp (-(‖k‖ ^ 2 / 2)) - gA)

lemma annS1_eq (k : ℂ) : annS1 k = Real.exp (-((√2) ^ 2 * ‖k‖ ^ 2 / 2)) - gA * Real.exp (-(1 ^ 2 * ‖k‖ ^ 2 / 2)) := by
  have e2 : Real.exp (-((√2) ^ 2 * ‖k‖ ^ 2 / 2)) = Real.exp (-(‖k‖ ^ 2 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul, Real.sq_sqrt (by norm_num)]; congr 1; push_cast; ring
  rw [annS1, e2, one_pow, one_mul]; ring

lemma annS1_eq_zero (k : ℂ) : annS1 k = 0 ↔ k ∈ S1 := by
  have h0 := (Real.exp_pos (-(‖k‖ ^ 2 / 2))).ne'
  rw [annS1, mul_eq_zero, or_iff_right h0, sub_eq_zero, gA, Real.exp_eq_exp]
  change _ ↔ ‖k‖ = 1
  constructor
  · intro h; exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)
  · intro h; rw [h]; norm_num

lemma annS1_memLp (F : Lp ℂ 2 P) : MemLp (fun k : ℂ => (annS1 k : ℂ)) 2 ((R2 P).spec F) := by
  have h := (gsp_memLp F (√2)).sub ((gsp_memLp F 1).const_mul ((gA : ℝ) : ℂ))
  refine h.ae_eq (Eventually.of_forall fun k => ?_)
  simp only [Pi.sub_apply]
  rw [annS1_eq]; push_cast; ring

lemma annih1_sp (hf : MemLp f 4 P) :
    ((R2 P).sp (incl P (toL4 hf)) (fun k => (annS1 k : ℂ)) : Ω → ℂ) =ᵐ[P] annih1 f := by
  set F := incl P (toL4 hf) with hF
  have e : (R2 P).sp F (fun k => (annS1 k : ℂ)) = (R2 P).op (gam (√2)) (fun _ => 1) F
      - ((gA : ℝ) : ℂ) • (R2 P).op (gam 1) (fun _ => 1) F := by
    have m1 := gsp_memLp F (√2)
    have m2 := (gsp_memLp F 1).const_mul ((gA : ℝ) : ℂ)
    rw [hF, gsp, gsp, ← hF, ← (R2 P).sp_smul (gsp_memLp F _), ← (R2 P).sp_sub m1 m2]
    congr 1; funext k; rw [annS1_eq]; push_cast; ring
  rw [e]
  filter_upwards [op_gavg hf (√2), op_gavg hf 1,
    Lp.coeFn_sub ((R2 P).op (gam (√2)) (fun _ => 1) F) (((gA : ℝ) : ℂ) • (R2 P).op (gam 1) (fun _ => 1) F),
    Lp.coeFn_smul ((gA : ℝ) : ℂ) ((R2 P).op (gam 1) (fun _ => 1) F)] with ω g1 g2 g3 g4
  rw [g3, Pi.sub_apply, g4, Pi.smul_apply, g1, g2]; rfl

/-- `(Δ+1)φ = 0` as an almost sure property of the sample functions -/
theorem circle_iff_annih (hf : MemLp f 4 P) : CircleField P f ↔ ∀ᵐ ω ∂P, annih1 f ω = 0 := by
  have h0 : CircleField P f ↔ ∀ᵐ k ∂(specF (toL4 hf)), k ∈ S1 := by
    constructor
    · rintro ⟨μ, h1, h2⟩
      rw [← h1.unique (isSpectral_specF hf)]; exact h2
    · intro h; exact ⟨_, isSpectral_specF hf, h⟩
  rw [h0]
  have h1 := annih1_sp hf
  have h2 := (R2 P).norm_sp_sq (annS1_memLp (incl P (toL4 hf)))
  have h3 : (∀ᵐ ω ∂P, annih1 f ω = 0) ↔ (R2 P).sp (incl P (toL4 hf)) (fun k => (annS1 k : ℂ)) = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    constructor
    · intro h; filter_upwards [h, h1] with ω g1 g2; rw [g2, g1]; rfl
    · intro h; filter_upwards [h, h1] with ω g1 g2; rw [← g2, g1]; rfl
  rw [h3, ← norm_eq_zero, ← sq_eq_zero_iff, h2,
    integral_eq_zero_iff_of_nonneg (fun k => by positivity) ((annS1_memLp _).integrable_norm_pow (by norm_num))]
  refine eventually_congr (Eventually.of_forall fun k => ?_)
  rw [← annS1_eq_zero]
  simp

end general

/-! ### Minimization over fields on path space -/

/-- A measurable set of uniformly bounded functions for which the spatial average of the energy density is `e`. -/
def LevelSet (r e : ℝ) (G : Set Path) : Prop := MeasurableSet G ∧ ∃ C : ℝ, ∀ g ∈ G, (∀ x, |eh r (g x)| ≤ C) ∧
  Tendsto (fun R => ∫ x, (eh r (g x) : ℂ) ∂(gam R)) atTop (𝓝 (e : ℂ))

lemma LevelSet.union {r e : ℝ} {G H : Set Path} (h : LevelSet r e G) (h' : LevelSet r e H) : LevelSet r e (G ∪ H) := by
  obtain ⟨m, C, hC⟩ := h
  obtain ⟨m', C', hC'⟩ := h'
  refine ⟨m.union m', max C C', ?_⟩
  rintro g (hg | hg)
  · exact ⟨fun x => ((hC g hg).1 x).trans (le_max_left _ _), (hC g hg).2⟩
  · exact ⟨fun x => ((hC' g hg).1 x).trans (le_max_right _ _), (hC' g hg).2⟩

lemma levelSet_zero (r : ℝ) : LevelSet r 0 {0} := by
  refine ⟨measurableSet_singleton _, 0, ?_⟩
  rintro g rfl
  refine ⟨fun x => by simp [eh, Path.zero_apply], ?_⟩
  simp [eh, Path.zero_apply]

theorem path_min {P : Measure Path} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Path P] {r e : ℝ} {G : Set Path}
    (hG : LevelSet r e G) (hf : MemLp Path.f₀ 4 P)
    (h : ∀ᵐ g ∂P, e ≤ energyF (comp P g) r Path.f₀ ∧ (energyF (comp P g) r Path.f₀ = e → ∀ᵐ g' ∂(comp P g), g' ∈ G)) :
    e ≤ energyF P r Path.f₀ ∧ (energyF P r Path.f₀ = e ↔ ∀ᵐ g ∂P, g ∈ G) := by
  obtain ⟨h1, h2⟩ := comp_energy hf r
  have h3 : ∫ g, (energyF (comp P g) r Path.f₀ - e) ∂P = energyF P r Path.f₀ - e := by
    rw [integral_sub h1 (integrable_const _), h2]; simp
  have h6 : 0 ≤ᵐ[P] fun g => energyF (comp P g) r Path.f₀ - e := by
    filter_upwards [h] with g hg using sub_nonneg.2 hg.1
  refine ⟨sub_nonneg.1 (h3 ▸ integral_nonneg_of_ae h6), fun he => ?_, fun hg => ?_⟩
  · rw [he, sub_self] at h3
    have h7 := (integral_eq_zero_iff_of_nonneg_ae h6 (h1.sub (integrable_const _))).1 h3
    refine null_of_comp hG.1.compl ?_
    filter_upwards [h7, h] with g g0 g1
    exact g1.2 (sub_eq_zero.1 g0)
  · obtain ⟨_, C, hC⟩ := hG
    exact energy_of_savg hf r e C (hg.mono hC)

section circle
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

/-- Reduction of the one-wavelength problem to ergodic fields on path space. -/
theorem circle_min (hf : MemLp f 4 P) (hc : CircleField P f) {r e : ℝ} {G : Set Path} (hG : LevelSet r e G)
    (h : ∀ (P' : Measure Path) [IsProbabilityMeasure P'] [VAddInvariantMeasure ℂ Path P'] [ErgodicVAdd ℂ Path P'],
      MemLp Path.f₀ 4 P' → CircleField P' Path.f₀ → e ≤ energyF P' r Path.f₀ ∧
        (energyF P' r Path.f₀ = e → ∀ᵐ g ∂P', g ∈ G)) :
    e ≤ energyF P r f ∧ (energyF P r f = e ↔ ∀ᵐ ω ∂P, ∃ g ∈ G, ∀ᵐ x : ℂ, f (x +ᵥ ω) = g x) := by
  obtain ⟨P', i1, i2, h1, h2, h3, h4⟩ := elastic_model hf (sharp_elastic hf hc.sharp)
  have hc' : CircleField P' Path.f₀ := by
    obtain ⟨μ, k1, k2⟩ := hc; exact ⟨μ, (h2 μ).2 k1, k2⟩
  rw [← h3, ← h4 G hG.1]
  have hm := Path.f₀_continuous.measurable
  refine path_min hG h1 ?_
  filter_upwards [comp_ergodic (P := P'), comp_memLp hm h1, dis_ae ((circle_iff_annih h1).1 hc')] with g g1 g2 g3
  exact h (comp P' g) g2 ((circle_iff_annih g2).2 g3)

end circle

/-! ### Hexagons and stripes as quasiperiodic functions -/

lemma eh_bound (r : ℝ) {s B : ℝ} (h : |s| ≤ B) : |eh r s| ≤ |r| * B ^ 2 + B ^ 3 + B ^ 4 := by
  have h0 := abs_nonneg s
  calc |eh r s| ≤ |r| * |s| ^ 2 + |s| ^ 3 + |s| ^ 4 := by
        rw [eh]
        refine (abs_add_le _ _).trans ?_
        refine add_le_add ((abs_sub _ _).trans ?_) (abs_pow _ _).le
        rw [abs_mul, abs_pow, abs_pow]
    _ ≤ _ := by gcongr

namespace Trig
variable {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq d] (T : Trig d ι) (b : d → ℂ)

lemma circle (h : ∀ i, ‖kv b (T.n i)‖ = 1) : CircleField (haar b) (T.f b) := by
  refine ⟨_, T.isSpectral b, ?_⟩
  rw [specM, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem (by simpa [S1] using h i)]; simp

omit [DecidableEq d] in
lemma ch_origin (n : d → ℤ) : ch n (0 : Flow b) = 1 := by
  rw [← shift_zero, ch_shift]; simp

/-- the function `x ↦ Σ c_i e^{ik_i·x}` belonging to the origin of the torus -/
lemma f_origin (x : ℂ) : T.f b (x +ᵥ (0 : Flow b)) = ∑ i, (T.c i * cexp ((⟪kv b (T.n i), x⟫_ℝ : ℂ) * I)).re := by
  have h := congrArg Complex.re (T.f_vadd b x 0)
  rw [ofReal_re, Complex.re_sum] at h
  rw [h]; exact Finset.sum_congr rfl fun i _ => by rw [ch_origin, mul_one]

/-- energy densities of the translates of a quasiperiodic function -/
lemma savg (hb : ∀ n : d → ℤ, kv b n = 0 → n = 0) (r : ℝ) (x₀ : ℂ) :
    Tendsto (fun R => ∫ x, (eh r (T.f b ((x - x₀) +ᵥ (0 : Flow b))) : ℂ) ∂(gam R)) atTop
      (𝓝 ((energyF (haar b) r (T.f b) : ℝ) : ℂ)) := by
  have hc : Continuous fun m : UnitAddTorus d => ((eh r (T.f b m) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((eh_continuous r).comp (T.f_continuous b))
  have h1 := Flow.tendsto_savg hb ((-x₀) +ᵥ (0 : Flow b)) ⟨_, hc⟩
  have e1 : tavg b ⟨_, hc⟩ = ((energyF (haar b) r (T.f b) : ℝ) : ℂ) := integral_complex_ofReal
  rw [e1] at h1
  refine h1.congr fun R => integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e2 : (x - x₀) +ᵥ (0 : Flow b) = x +ᵥ ((-x₀) +ᵥ (0 : Flow b)) := by rw [vadd_vadd, sub_eq_add_neg]
  simp only [e2]; rfl

end Trig

/-- the generators of the lattice of a hexagon -/
noncomputable def hexB (w : ℂ) : Fin 2 → ℂ := ![w, om * w]
def hexN : Fin 6 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![-1, -1], ![-1, 0], ![0, -1], ![1, 1]]
def stripeN : Fin 2 → Fin 1 → ℤ := ![![1], ![-1]]
lemma hexN3 : ∑ i, ∑ j, ∑ k, (if hexN i + hexN j + hexN k = 0 then 1 else 0) = 12 := by decide +kernel
lemma hexN4 : ∑ i, ∑ j, ∑ k, ∑ m, (if hexN i + hexN j + hexN k + hexN m = 0 then 1 else 0) = 90 := by decide +kernel
lemma stripeN3 : ∑ i, ∑ j, ∑ k, (if stripeN i + stripeN j + stripeN k = 0 then 1 else 0) = 0 := by decide +kernel
lemma stripeN4 : ∑ i, ∑ j, ∑ k, ∑ m, (if stripeN i + stripeN j + stripeN k + stripeN m = 0 then 1 else 0) = 6 := by decide +kernel
/-- the hexagonal polynomial -/
noncomputable def hexT (t : ℝ) : Trig (Fin 2) (Fin 6) where
  n := hexN
  c _ := t
  neg := ![3, 4, 5, 0, 1, 2]
  inj := by decide
  n_neg := by decide
  c_neg _ := by rw [conj_ofReal]

noncomputable def stripeB (w : ℂ) : Fin 1 → ℂ := ![w]
/-- the stripe polynomial -/
noncomputable def stripeT (A : ℝ) : Trig (Fin 1) (Fin 2) where
  n := stripeN
  c _ := A
  neg := ![1, 0]
  inj := by decide
  n_neg := by decide
  c_neg _ := by rw [conj_ofReal]

lemma om_sq_mul (w : ℂ) : om ^ 2 * w = -w - om * w := by linear_combination w * om_sum

lemma hex_kv (t : ℝ) (w : ℂ) : ∀ i, kv (hexB w) ((hexT t).n i) = ![w, om * w, om ^ 2 * w, -w, -(om * w), -(om ^ 2 * w)] i := by
  intro i
  fin_cases i <;> simp [kv, hexB, hexT, hexN, om_sq_mul] <;> ring

lemma stripe_kv (A : ℝ) (w : ℂ) : ∀ i, kv (stripeB w) ((stripeT A).n i) = ![w, -w] i := by
  intro i
  fin_cases i <;> simp [kv, stripeB, stripeT, stripeN]

lemma hex_indep {w : ℂ} (hw : ‖w‖ = 1) (n : Fin 2 → ℤ) (h : kv (hexB w) n = 0) : n = 0 := by
  have hwn : w ≠ 0 := by rintro rfl; simp at hw
  have h1 : ((n 0 : ℂ) + n 1 * om) * w = 0 := by
    rw [← h]; simp [kv, hexB, Fin.sum_univ_two]; ring
  have h2 := (mul_eq_zero.1 h1).resolve_right hwn
  rw [om_eq] at h2
  have h3 := congrArg Complex.im h2
  have h4 := congrArg Complex.re h2
  simp at h3 h4
  rw [h3] at h4
  norm_num at h4
  funext i; fin_cases i
  · exact h4
  · exact h3

lemma stripe_indep {w : ℂ} (hw : ‖w‖ = 1) (n : Fin 1 → ℤ) (h : kv (stripeB w) n = 0) : n = 0 := by
  have hwn : w ≠ 0 := by rintro rfl; simp at hw
  have h1 : (n 0 : ℂ) * w = 0 := by rw [← h]; simp [kv, stripeB]
  have h2 := (mul_eq_zero.1 h1).resolve_right hwn
  funext i; fin_cases i
  exact_mod_cast h2

lemma hex_fun (t : ℝ) (w x₀ x : ℂ) : hexFun t w x₀ x = (hexT t).f (hexB w) ((x - x₀) +ᵥ (0 : Flow (hexB w))) := by
  rw [Trig.f_origin]
  simp only [hex_kv, Fin.sum_univ_six]
  change _ = ((t : ℂ) * _).re + ((t : ℂ) * _).re + ((t : ℂ) * _).re + ((t : ℂ) * _).re + ((t : ℂ) * _).re + ((t : ℂ) * _).re
  simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hexFun]
  have e0 : (![w, om * w, om ^ 2 * w, -w, -(om * w), -(om ^ 2 * w)] : Fin 6 → ℂ) 0 = w := rfl
  have e1 : (![w, om * w, om ^ 2 * w, -w, -(om * w), -(om ^ 2 * w)] : Fin 6 → ℂ) 1 = om * w := rfl
  have e2 : (![w, om * w, om ^ 2 * w, -w, -(om * w), -(om ^ 2 * w)] : Fin 6 → ℂ) 2 = om ^ 2 * w := rfl
  have e3 : (![w, om * w, om ^ 2 * w, -w, -(om * w), -(om ^ 2 * w)] : Fin 6 → ℂ) 3 = -w := rfl
  have e4 : (![w, om * w, om ^ 2 * w, -w, -(om * w), -(om ^ 2 * w)] : Fin 6 → ℂ) 4 = -(om * w) := rfl
  have e5 : (![w, om * w, om ^ 2 * w, -w, -(om * w), -(om ^ 2 * w)] : Fin 6 → ℂ) 5 = -(om ^ 2 * w) := rfl
  rw [e0, e1, e2, e3, e4, e5, inner_neg_left, inner_neg_left, inner_neg_left, Real.cos_neg, Real.cos_neg, Real.cos_neg]
  ring

lemma stripe_fun (A : ℝ) (w x₀ x : ℂ) : stripeFun A w x₀ x = (stripeT A).f (stripeB w) ((x - x₀) +ᵥ (0 : Flow (stripeB w))) := by
  rw [Trig.f_origin]
  simp only [stripe_kv, Fin.sum_univ_two]
  change _ = ((A : ℂ) * _).re + ((A : ℂ) * _).re
  simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, stripeFun]
  have e0 : (![w, -w] : Fin 2 → ℂ) 0 = w := rfl
  have e1 : (![w, -w] : Fin 2 → ℂ) 1 = -w := rfl
  rw [e0, e1, inner_neg_left, Real.cos_neg]; ring

lemma count3 {ι d : Type*} [Fintype ι] [DecidableEq d] [Fintype d] (n : ι → d → ℤ) (t : ℝ) {N : ℕ}
    (h : ∑ i, ∑ j, ∑ k, (if n i + n j + n k = 0 then 1 else 0) = N) :
    ∑ i, ∑ j, ∑ k, (if n i + n j + n k = 0 then (t : ℂ) * t * t else 0) = ((N * t ^ 3 : ℝ) : ℂ) := by
  rw [← h]; push_cast
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp <;> ring

lemma count4 {ι d : Type*} [Fintype ι] [DecidableEq d] [Fintype d] (n : ι → d → ℤ) (t : ℝ) {N : ℕ}
    (h : ∑ i, ∑ j, ∑ k, ∑ m, (if n i + n j + n k + n m = 0 then 1 else 0) = N) :
    ∑ i, ∑ j, ∑ k, ∑ m, (if n i + n j + n k + n m = 0 then (t : ℂ) * t * t * t else 0) = ((N * t ^ 4 : ℝ) : ℂ) := by
  rw [← h]; push_cast
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp <;> ring

/-- the energy of the hexagonal pattern -/
lemma hex_energy (r t : ℝ) (w : ℂ) : energyF (haar (hexB w)) r ((hexT t).f (hexB w)) = 6 * r * t ^ 2 - 12 * t ^ 3 + 90 * t ^ 4 := by
  have m2 : ∫ l, (hexT t).f (hexB w) l ^ 2 ∂(haar (hexB w)) = 6 * t ^ 2 := by rw [Trig.mean2]; simp [hexT]
  have m3 : ∫ l, (hexT t).f (hexB w) l ^ 3 ∂(haar (hexB w)) = (12 : ℕ) * t ^ 3 := by
    have h := (hexT t).mean3 (hexB w)
    have h' := h.trans (count3 hexN t hexN3)
    exact_mod_cast h'
  have m4 : ∫ l, (hexT t).f (hexB w) l ^ 4 ∂(haar (hexB w)) = (90 : ℕ) * t ^ 4 := by
    have h := (hexT t).mean4 (hexB w)
    have h' := h.trans (count4 hexN t hexN4)
    exact_mod_cast h'
  rw [energyF_eq ((hexT t).f_memLp _), m2, m3, m4]; push_cast; ring

/-- the energy of the stripe pattern -/
lemma stripe_energy (r A : ℝ) (w : ℂ) : energyF (haar (stripeB w)) r ((stripeT A).f (stripeB w)) = 2 * r * A ^ 2 + 6 * A ^ 4 := by
  have m2 : ∫ l, (stripeT A).f (stripeB w) l ^ 2 ∂(haar (stripeB w)) = 2 * A ^ 2 := by rw [Trig.mean2]; simp [stripeT]
  have m3 : ∫ l, (stripeT A).f (stripeB w) l ^ 3 ∂(haar (stripeB w)) = (0 : ℕ) * A ^ 3 := by
    have h := (stripeT A).mean3 (stripeB w)
    have h' := h.trans (count3 stripeN A stripeN3)
    exact_mod_cast h'
  have m4 : ∫ l, (stripeT A).f (stripeB w) l ^ 4 ∂(haar (stripeB w)) = (6 : ℕ) * A ^ 4 := by
    have h := (stripeT A).mean4 (stripeB w)
    have h' := h.trans (count4 stripeN A stripeN4)
    exact_mod_cast h'
  rw [energyF_eq ((stripeT A).f_memLp _), m2, m3, m4]; push_cast; ring

/-! ### The sets of minimizers -/

lemma hexFun_cont (t : ℝ) : Continuous fun p : (Circle × ℂ) × ℂ => hexFun t (p.1.1 : ℂ) p.1.2 p.2 := by
  have h0 : Continuous fun p : (Circle × ℂ) × ℂ => (p.1.1 : ℂ) := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have h1 : Continuous fun p : (Circle × ℂ) × ℂ => p.2 - p.1.2 := by fun_prop
  unfold hexFun
  exact continuous_const.mul (((Real.continuous_cos.comp (h0.inner h1)).add
    (Real.continuous_cos.comp ((continuous_const.mul h0).inner h1))).add (Real.continuous_cos.comp ((continuous_const.mul h0).inner h1)))

lemma stripeFun_cont (A : ℝ) : Continuous fun p : (Circle × ℂ) × ℂ => stripeFun A (p.1.1 : ℂ) p.1.2 p.2 := by
  have h0 : Continuous fun p : (Circle × ℂ) × ℂ => (p.1.1 : ℂ) := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have h1 : Continuous fun p : (Circle × ℂ) × ℂ => p.2 - p.1.2 := by fun_prop
  unfold stripeFun
  exact continuous_const.mul (Real.continuous_cos.comp (h0.inner h1))

/-- the set of functions given by a jointly continuous family is measurable -/
lemma family_meas {Y : Type*} [TopologicalSpace Y] [SigmaCompactSpace Y] {F : Y → ℂ → ℝ}
    (hF : Continuous fun p : Y × ℂ => F p.1 p.2) : MeasurableSet {g : Path | ∃ y, ∀ x, g x = F y x} := by
  let G : C(Y × ℂ, ℝ) := ⟨fun p => F p.1 p.2, hF⟩
  let c : Y → Path := fun y => G.curry y
  have hc : Continuous c := G.curry.continuous
  have e : {g : Path | ∃ y, ∀ x, g x = F y x} = Set.range c := by
    ext g; constructor
    · rintro ⟨y, h⟩; exact ⟨y, Path.ext fun x => (h x).symm⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, fun x => rfl⟩
  rw [e]
  obtain ⟨K, hK, hU⟩ := isSigmaCompact_range hc
  rw [← hU]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

/-- hexagons of amplitude `t`, as a set of functions -/
def hexSet (t : ℝ) : Set Path := {g | ∃ p : Circle × ℂ, ∀ x, g x = hexFun t (p.1 : ℂ) p.2 x}
def stripeSet (A : ℝ) : Set Path := {g | ∃ p : Circle × ℂ, ∀ x, g x = stripeFun A (p.1 : ℂ) p.2 x}

lemma hexSet_level (r t : ℝ) : LevelSet r (6 * r * t ^ 2 - 12 * t ^ 3 + 90 * t ^ 4) (hexSet t) := by
  refine ⟨family_meas (F := fun p : Circle × ℂ => hexFun t (p.1 : ℂ) p.2) (hexFun_cont t),
    |r| * (2 * |t| * 3) ^ 2 + (2 * |t| * 3) ^ 3 + (2 * |t| * 3) ^ 4, ?_⟩
  rintro g ⟨⟨w, x₀⟩, h⟩
  refine ⟨fun x => eh_bound r ?_, ?_⟩
  · rw [h, hexFun, abs_mul, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans ?_
    linarith [Real.abs_cos_le_one ⟪(w : ℂ), x - x₀⟫_ℝ, Real.abs_cos_le_one ⟪om * (w : ℂ), x - x₀⟫_ℝ, Real.abs_cos_le_one ⟪om ^ 2 * (w : ℂ), x - x₀⟫_ℝ]
  · have h1 := (hexT t).savg (hexB (w : ℂ)) (hex_indep (Circle.norm_coe w)) r x₀
    rw [hex_energy] at h1
    refine h1.congr fun R => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [h, hex_fun]

lemma stripeSet_level (r A : ℝ) : LevelSet r (2 * r * A ^ 2 + 6 * A ^ 4) (stripeSet A) := by
  refine ⟨family_meas (F := fun p : Circle × ℂ => stripeFun A (p.1 : ℂ) p.2) (stripeFun_cont A),
    |r| * (2 * |A| * 1) ^ 2 + (2 * |A| * 1) ^ 3 + (2 * |A| * 1) ^ 4, ?_⟩
  rintro g ⟨⟨w, x₀⟩, h⟩
  refine ⟨fun x => eh_bound r ?_, ?_⟩
  · rw [h, stripeFun, abs_mul, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
  · have h1 := (stripeT A).savg (stripeB (w : ℂ)) (stripe_indep (Circle.norm_coe w)) r x₀
    rw [stripe_energy] at h1
    refine h1.congr fun R => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [h, stripe_fun]

lemma toCircle_of {w : ℂ} (hw : ‖w‖ = 1) : ∃ z : Circle, (z : ℂ) = w :=
  ⟨⟨w, by rw [Submonoid.unitSphere, Submonoid.mem_mk]; simpa using hw⟩, rfl⟩

lemma isHex_iff {t : ℝ} {φ : ℂ → ℝ} : IsHex t φ ↔ ∃ g ∈ hexSet t, ∀ᵐ x : ℂ, φ x = g x := by
  constructor
  · rintro ⟨w, hw, x₀, h⟩
    obtain ⟨z, rfl⟩ := toCircle_of hw
    have hc : Continuous (hexFun t (z : ℂ) x₀) := by unfold hexFun; fun_prop
    exact ⟨Path.mk _ hc, ⟨(z, x₀), Path.mk_apply _ hc⟩, by simp only [Path.mk_apply]; exact h⟩
  · rintro ⟨g, ⟨⟨z, x₀⟩, h1⟩, h⟩
    exact ⟨z, Circle.norm_coe z, x₀, by filter_upwards [h] with x hx; rw [hx, h1]⟩

lemma isStripe_iff {A : ℝ} {φ : ℂ → ℝ} : IsStripe A φ ↔ ∃ g ∈ stripeSet A, ∀ᵐ x : ℂ, φ x = g x := by
  constructor
  · rintro ⟨w, hw, x₀, h⟩
    obtain ⟨z, rfl⟩ := toCircle_of hw
    have hc : Continuous (stripeFun A (z : ℂ) x₀) := by unfold stripeFun; fun_prop
    exact ⟨Path.mk _ hc, ⟨(z, x₀), Path.mk_apply _ hc⟩, by simp only [Path.mk_apply]; exact h⟩
  · rintro ⟨g, ⟨⟨z, x₀⟩, h1⟩, h⟩
    exact ⟨z, Circle.norm_coe z, x₀, by filter_upwards [h] with x hx; rw [hx, h1]⟩

/-- on path space, sample functions are recovered exactly -/
lemma path_mem {P : Measure Path} {G : Set Path} (h : ∀ᵐ g ∂P, ∃ g' ∈ G, ∀ᵐ x : ℂ, Path.f₀ (x +ᵥ g) = g' x) : ∀ᵐ g ∂P, g ∈ G := by
  filter_upwards [h] with g ⟨g', h1, h2⟩
  have h7 := (Continuous.ae_eq_iff_eq volume (map_continuous g) (map_continuous g')).1 (by
    filter_upwards [h2] with x hx; rw [← hx, Path.f₀_vadd])
  have h8 : g = g' := Path.ext fun x => congrFun h7 x
  rw [h8]; exact h1

lemma path_zero {P : Measure Path} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Path P] (hf : MemLp Path.f₀ 4 P)
    (h : √((∫ g, Path.f₀ g ^ 2 ∂P) / 6) = 0) : ∀ᵐ g ∂P, g = 0 := by
  have h0 : 0 ≤ ∫ g, Path.f₀ g ^ 2 ∂P := integral_nonneg fun g => sq_nonneg _
  have h1 : ∫ g, Path.f₀ g ^ 2 ∂P = 0 := by
    have := (Real.sqrt_eq_zero (by positivity)).1 h; linarith
  have h2 := (integral_eq_zero_iff_of_nonneg (fun g => sq_nonneg (Path.f₀ g)) (int2 hf)).1 h1
  have h3 : ∀ᵐ g ∂P, Path.f₀ g = 0 := by filter_upwards [h2] with g h; simpa using h
  refine path_mem (G := {0}) ?_
  filter_upwards [ae_orbit h3] with g hg
  exact ⟨0, rfl, by filter_upwards [hg] with x hx; rw [hx, Path.zero_apply]⟩

/-! ### Theorem 1.4 -/
section thm
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

lemma eh1_eq (t : ℝ) : 6 * rh t * t ^ 2 - 12 * t ^ 3 + 90 * t ^ 4 = eh1 t := by rw [rh, eh1]; ring

/-- **Theorem 1.4, hexagons.** For `-(21+9√6)/20 < r < 1/15` the minimum of `E_r` over the stationary fields with
`(Δ+1)φ = 0` is `6t³(1-15t)`, `t = (1+√(1-40r/3))/20`, and the minimizers are the fields almost all of whose sample
functions are hexagons `2t Σ_j cos(ω^j·x)` up to translation and rotation. -/
theorem theorem_1_4_hexagons (hf : MemLp f 4 P) (hc : CircleField P f) {r : ℝ} (h1 : -((21 + 9 * √6) / 20) < r) (h2 : r < 1 / 15) :
    eh1 (tHex r) ≤ energyF P r f ∧
      (energyF P r f = eh1 (tHex r) ↔ ∀ᵐ ω ∂P, IsHex (tHex r) fun x => f (x +ᵥ ω)) := by
  have hr := rh_tHex (r := r) (by linarith)
  have k1 : 1 / 15 < tHex r := by
    have := tHex_lt (r := 1 / 15) (by norm_num) h2; rwa [tHex_fifteenth] at this
  have k2 : tHex r < ts := by
    have := tHex_lt (r := r) (by linarith) h1; rwa [tHex_ts] at this
  set t := tHex r
  have hL := hexSet_level r t
  rw [← hr, eh1_eq, hr] at hL
  simp only [isHex_iff]
  refine circle_min hf hc hL fun P' _ _ _ hf' hc' => ?_
  obtain ⟨g1, g2⟩ := circle_ergodic hf' hc' r
  obtain ⟨g3, g4⟩ := gs_hex k1.le k2 (Real.sqrt_nonneg ((∫ g, Path.f₀ g ^ 2 ∂P') / 6))
  rw [hr] at g3 g4
  refine ⟨g3.trans g1, fun he => ?_⟩
  obtain ⟨g5, g6⟩ := g4 (le_antisymm (g1.trans he.le) g3)
  rcases g5 with g5 | ⟨_, g5⟩
  · have g7 := (g2 (he.trans (by rw [g5, ← hr, gs_small (by linarith [ts_bounds.2]), eh1_eq])) (by rw [g5]; linarith)).1 g6
    rw [g5] at g7
    simp only [isHex_iff] at g7
    exact path_mem g7
  · linarith

/-- **Theorem 1.4, `r = 1/15`**: the minimum is `0`, attained by `0` and the hexagons with `t = 1/15`. -/
theorem theorem_1_4_fifteenth (hf : MemLp f 4 P) (hc : CircleField P f) :
    0 ≤ energyF P (1 / 15) f ∧ (energyF P (1 / 15) f = 0 ↔
      ∀ᵐ ω ∂P, (∀ᵐ x : ℂ, f (x +ᵥ ω) = 0) ∨ IsHex (1 / 15) fun x => f (x +ᵥ ω)) := by
  have hr : rh (1 / 15) = 1 / 15 := by norm_num [rh]
  have he0 : eh1 (1 / 15) = 0 := by norm_num [eh1]
  have hL := hexSet_level (1 / 15) (1 / 15)
  have e0 : 6 * (1 / 15 : ℝ) * (1 / 15) ^ 2 - 12 * (1 / 15) ^ 3 + 90 * (1 / 15) ^ 4 = 0 := by norm_num
  rw [e0] at hL
  have hL2 := (levelSet_zero (1 / 15)).union hL
  have key := circle_min hf hc hL2 fun P' _ _ _ hf' hc' => ?_
  · refine ⟨key.1, key.2.trans (eventually_congr (Eventually.of_forall fun ω => ?_))⟩
    rw [isHex_iff]
    constructor
    · rintro ⟨g, hg | hg, h⟩
      · left; rw [Set.mem_singleton_iff] at hg; subst hg
        filter_upwards [h] with x hx; rw [hx, Path.zero_apply]
      · right; exact ⟨g, hg, h⟩
    · rintro (h | ⟨g, hg, h⟩)
      · exact ⟨0, Or.inl rfl, by filter_upwards [h] with x hx; rw [hx, Path.zero_apply]⟩
      · exact ⟨g, Or.inr hg, h⟩
  · obtain ⟨g1, g2⟩ := circle_ergodic hf' hc' (1 / 15)
    obtain ⟨g3, g4⟩ := gs_hex (t := 1 / 15) le_rfl (by linarith [ts_bounds.1]) (Real.sqrt_nonneg ((∫ g, Path.f₀ g ^ 2 ∂P') / 6))
    rw [hr, he0] at g3 g4
    refine ⟨g3.trans g1, fun he => ?_⟩
    obtain ⟨g5, g6⟩ := g4 (le_antisymm (g1.trans he.le) g3)
    rcases g5 with g5 | ⟨g5, _⟩
    · have g7 := (g2 (he.trans (by rw [g5, gs_small (by norm_num)]; norm_num)) (by rw [g5]; norm_num)).1 g6
      rw [g5] at g7
      simp only [isHex_iff] at g7
      filter_upwards [path_mem g7] with g hg using Or.inr hg
    · filter_upwards [path_zero hf' g5] with g hg using Or.inl hg

/-- **Theorem 1.4, `r > 1/15`**: the only minimizer is `0`. -/
theorem theorem_1_4_zero (hf : MemLp f 4 P) (hc : CircleField P f) {r : ℝ} (hr : 1 / 15 < r) :
    0 ≤ energyF P r f ∧ (energyF P r f = 0 ↔ f =ᵐ[P] 0) := by
  have h1 := (theorem_1_4_fifteenth hf hc).1
  have h2 : energyF P r f = energyF P (1 / 15) f + (r - 1 / 15) * ∫ ω, f ω ^ 2 ∂P := by
    rw [energyF_eq hf, energyF_eq hf]; ring
  have h3 : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h4 : 0 < r - 1 / 15 := by linarith
  refine ⟨by rw [h2]; positivity, fun h => ?_, fun h => ?_⟩
  · rw [h2] at h
    have h5 : ∫ ω, f ω ^ 2 ∂P = 0 := by
      by_contra h6
      have : 0 < ∫ ω, f ω ^ 2 ∂P := lt_of_le_of_ne h3 (Ne.symm h6)
      nlinarith
    have h6 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (f ω)) (int2 hf)).1 h5
    filter_upwards [h6] with ω h; simpa using h
  · rw [energyF, integral_congr_ae (g := fun _ => 0)]
    · simp
    · filter_upwards [h] with ω h; simp [h]

lemma stripe_amp {r s : ℝ} (hs : 0 ≤ s) (h : s ^ 2 = -r / 18) : √3 * s = √(-r / 6) := by
  rw [← Real.sqrt_sq hs, h, ← Real.sqrt_mul (by norm_num)]; congr 1; ring

lemma stripe_level_eq {r : ℝ} (hr : r ≤ 0) : 2 * r * √(-r / 6) ^ 2 + 6 * √(-r / 6) ^ 4 = -(r ^ 2 / 6) := by
  have h : √(-r / 6) ^ 2 = -r / 6 := Real.sq_sqrt (by linarith)
  have h4 : √(-r / 6) ^ 4 = (√(-r / 6) ^ 2) ^ 2 := by ring
  rw [h4, h]; ring

lemma gs_at_stripe {r s : ℝ} (h : s ^ 2 = -r / 18) (h3 : 1 / 3 < s) : gs r s = -(r ^ 2 / 6) := by
  rw [gs_large h3.le, stripe_id, h]; ring

/-- **Theorem 1.4, stripes.** For `r < -(21+9√6)/20` the minimum is `-r²/6`, and the minimizers are the fields almost
all of whose sample functions are stripes `2√(-r/6) cos x₁` up to translation and rotation. -/
theorem theorem_1_4_stripes (hf : MemLp f 4 P) (hc : CircleField P f) {r : ℝ} (h1 : r < -((21 + 9 * √6) / 20)) :
    -(r ^ 2 / 6) ≤ energyF P r f ∧
      (energyF P r f = -(r ^ 2 / 6) ↔ ∀ᵐ ω ∂P, IsStripe (√(-r / 6)) fun x => f (x +ᵥ ω)) := by
  have h0 : 0 ≤ √6 := Real.sqrt_nonneg _
  have hr0 : r < 0 := by linarith
  have hr := rh_tHex (r := r) (by linarith)
  have k2 : ts < tHex r := by
    have := tHex_lt (r := -((21 + 9 * √6) / 20)) (by linarith) h1; rwa [tHex_ts] at this
  have hL := stripeSet_level r (√(-r / 6))
  rw [stripe_level_eq hr0.le] at hL
  simp only [isStripe_iff]
  refine circle_min hf hc hL fun P' _ _ _ hf' hc' => ?_
  obtain ⟨g1, g2⟩ := circle_ergodic hf' hc' r
  have hs0 := Real.sqrt_nonneg ((∫ g, Path.f₀ g ^ 2 ∂P') / 6)
  obtain ⟨g3, g4⟩ := gs_stripe k2 hs0
  rw [hr] at g3 g4
  refine ⟨g3.trans g1, fun he => ?_⟩
  obtain ⟨g5, g6⟩ := g4 (le_antisymm (g1.trans he.le) g3)
  have g7 := (g2 (he.trans (gs_at_stripe g5 g6).symm) (by linarith)).2 g6
  rw [stripe_amp hs0 g5] at g7
  simp only [isStripe_iff] at g7
  exact path_mem g7

/-- **Theorem 1.4, coexistence.** For `r = -(21+9√6)/20` the minimizers are the mixtures of hexagons with
`t = (4+√6)/20` and stripes. -/
theorem theorem_1_4_coexistence (hf : MemLp f 4 P) (hc : CircleField P f) {r : ℝ} (h1 : r = -((21 + 9 * √6) / 20)) :
    -(r ^ 2 / 6) ≤ energyF P r f ∧ (energyF P r f = -(r ^ 2 / 6) ↔
      ∀ᵐ ω ∂P, (IsHex ((4 + √6) / 20) fun x => f (x +ᵥ ω)) ∨ IsStripe (√(-r / 6)) fun x => f (x +ᵥ ω)) := by
  have h0 : 0 ≤ √6 := Real.sqrt_nonneg _
  have hr0 : r < 0 := by linarith
  have hr : rh ts = r := by rw [rh_ts, h1]
  have hL := stripeSet_level r (√(-r / 6))
  rw [stripe_level_eq hr0.le] at hL
  have hL1 := hexSet_level r ts
  rw [← hr, eh1_eq, compare_eq, hr] at hL1
  have hL2 := hL1.union hL
  have key := circle_min hf hc hL2 fun P' _ _ _ hf' hc' => ?_
  · refine ⟨key.1, key.2.trans (eventually_congr (Eventually.of_forall fun ω => ?_))⟩
    rw [isHex_iff, isStripe_iff]
    constructor
    · rintro ⟨g, hg | hg, h⟩
      · left; exact ⟨g, hg, h⟩
      · right; exact ⟨g, hg, h⟩
    · rintro (⟨g, hg, h⟩ | ⟨g, hg, h⟩)
      · exact ⟨g, Or.inl hg, h⟩
      · exact ⟨g, Or.inr hg, h⟩
  · obtain ⟨g1, g2⟩ := circle_ergodic hf' hc' r
    have hs0 := Real.sqrt_nonneg ((∫ g, Path.f₀ g ^ 2 ∂P') / 6)
    obtain ⟨g3, g4⟩ := gs_coexist hs0
    rw [hr] at g3 g4
    refine ⟨g3.trans g1, fun he => ?_⟩
    have g0 := le_antisymm (g1.trans he.le) g3
    rcases g4 g0 with ⟨g5, g6⟩ | ⟨g5, g6⟩
    · have g7 := (g2 (he.trans g0.symm) (by rw [g5]; linarith [ts_bounds.1])).1 g6
      rw [g5] at g7
      simp only [isHex_iff] at g7
      filter_upwards [path_mem g7] with g hg using Or.inl hg
    · have g7 := (g2 (he.trans g0.symm) (by linarith)).2 g6
      rw [stripe_amp hs0 g5] at g7
      simp only [isStripe_iff] at g7
      filter_upwards [path_mem g7] with g hg using Or.inr hg

end thm

/-- The minimum in Theorem 1.4 is attained by an ergodic field of hexagons. -/
theorem theorem_1_4_hex_attained {r : ℝ} (hr : r ≤ 3 / 40) {w : ℂ} (hw : ‖w‖ = 1) :
    ErgodicVAdd ℂ (Flow (hexB w)) (haar (hexB w)) ∧ MemLp ((hexT (tHex r)).f (hexB w)) 4 (haar (hexB w)) ∧
    CircleField (haar (hexB w)) ((hexT (tHex r)).f (hexB w)) ∧
    energyF (haar (hexB w)) r ((hexT (tHex r)).f (hexB w)) = eh1 (tHex r) := by
  refine ⟨Flow.ergodic (hex_indep hw), (hexT _).f_memLp _, (hexT _).circle _ fun i => ?_, ?_⟩
  · rw [hex_kv]
    have h1 : ‖om * w‖ = 1 := by rw [norm_mul, om_norm, hw, one_mul]
    have h2 : ‖om ^ 2 * w‖ = 1 := by rw [norm_mul, norm_pow, om_norm, hw]; norm_num
    fin_cases i
    · exact hw
    · exact h1
    · exact h2
    · exact (norm_neg w).trans hw
    · exact (norm_neg _).trans h1
    · exact (norm_neg _).trans h2
  · rw [hex_energy]; have := eh1_eq (tHex r); rwa [rh_tHex hr] at this

/-- The minimum in Theorem 1.4 is attained by an ergodic field of stripes. -/
theorem theorem_1_4_stripe_attained {r : ℝ} (hr : r ≤ 0) {w : ℂ} (hw : ‖w‖ = 1) :
    ErgodicVAdd ℂ (Flow (stripeB w)) (haar (stripeB w)) ∧ MemLp ((stripeT (√(-r / 6))).f (stripeB w)) 4 (haar (stripeB w)) ∧
    CircleField (haar (stripeB w)) ((stripeT (√(-r / 6))).f (stripeB w)) ∧
    energyF (haar (stripeB w)) r ((stripeT (√(-r / 6))).f (stripeB w)) = -(r ^ 2 / 6) := by
  refine ⟨Flow.ergodic (stripe_indep hw), (stripeT _).f_memLp _, (stripeT _).circle _ fun i => ?_, ?_⟩
  · rw [stripe_kv]
    fin_cases i
    · exact hw
    · exact (norm_neg w).trans hw
  · rw [stripe_energy, stripe_level_eq hr]

end Dodecagonal
