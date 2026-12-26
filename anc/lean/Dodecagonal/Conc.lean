import Dodecagonal.Near
import Dodecagonal.MatPos
import Dodecagonal.SOS

/-! # Spectral supports of near-shell fields and their products -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped SchwartzMap InnerProductSpace ENNReal

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)

/-- the spectral measure lives on `s` -/
def Con (f : X) (s : Set ℂ) : Prop := ∀ᵐ k ∂(R.spec f), k ∈ s
variable {R} {f g : X} {s t : Set ℂ}
lemma Con.mono (h : R.Con f s) (hst : s ⊆ t) : R.Con f t := Eventually.mono h fun _ hk => hst hk
lemma Con.inter (h : R.Con f s) (h' : R.Con f t) : R.Con f (s ∩ t) := Filter.Eventually.and h h'

lemma ind_bmr (hs : MeasurableSet s) : Bmr (s.indicator fun _ => 1) :=
  ⟨measurable_const.indicator hs, 1, fun k => by by_cases h : k ∈ s <;> simp [h]⟩
lemma con_iff (hs : MeasurableSet s) : R.Con f s ↔ R.rs f (sᶜ.indicator fun _ => 1) = 0 := by
  have h1 := R.norm_sp_sq (f := f) ((ind_bmr hs.compl).bmu.memLp _)
  have e : ∀ k : ℂ, ‖((sᶜ.indicator (fun _ => (1 : ℝ)) k : ℝ) : ℂ)‖ ^ 2 = sᶜ.indicator (fun _ => (1 : ℝ)) k := by
    intro k; by_cases h : k ∈ s <;> simp [h]
  simp only [e] at h1
  rw [integral_indicator hs.compl, setIntegral_const, smul_eq_mul, mul_one] at h1
  constructor
  · intro h
    have h2 : R.spec f sᶜ = 0 := h
    rw [Measure.real, h2, ENNReal.toReal_zero] at h1
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  · intro h
    rw [rs] at h
    rw [h, norm_zero, zero_pow two_ne_zero] at h1
    have h2 : R.spec f sᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h1.symm
    exact h2
lemma Con.add (hs : MeasurableSet s) (h : R.Con f s) (h' : R.Con g s) : R.Con (f + g) s := by
  rw [con_iff hs] at h h' ⊢
  rw [R.rs_vadd (ind_bmr hs.compl), h, h', add_zero]
lemma Con.smul (hs : MeasurableSet s) (h : R.Con f s) (c : ℂ) : R.Con (c • f) s := by
  rw [con_iff hs] at h ⊢
  rw [R.rs_vsmul (ind_bmr hs.compl), h, smul_zero]

/-- on the support of the spectral measure, multipliers can be changed outside -/
lemma Con.rs_congr {a b : ℂ → ℝ} (h : R.Con f s) (ha : MemLp (fun k => (a k : ℂ)) 2 (R.spec f)) (e : ∀ k ∈ s, a k = b k) : R.rs f a = R.rs f b :=
  R.sp_congr ha (Eventually.mono h fun k hk => congrArg (fun x : ℝ => (x : ℂ)) (e k hk))

lemma rs_one (f : X) : R.rs f (fun _ => 1) = f := by rw [rs]; simp only [ofReal_one]; exact R.sp_one

lemma Con.ind (hs : MeasurableSet s) (h : R.Con f s) : R.rs f (s.indicator fun _ => 1) = f := by
  conv_rhs => rw [← rs_one (R := R) f]
  exact h.rs_congr ((ind_bmr hs).bmu.memLp _) fun k hk => by simp [hk]

lemma con_orth (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) (h : R.Con f s) (h' : R.Con g t) : ⟪f, g⟫_ℂ = 0 := by
  rw [← h.ind hs, ← h'.ind ht, R.rs_inner (ind_bmr hs) (ind_bmr ht)]
  have e : (fun k => (s.indicator (fun _ => (1 : ℝ)) k) * (t.indicator (fun _ => (1 : ℝ)) k)) = fun _ => 0 := by
    funext k
    by_cases h1 : k ∈ s
    · have h2 : k ∉ t := fun h2 => Set.disjoint_left.1 hd h1 h2
      simp [h2]
    · simp [h1]
  rw [e]
  have : R.rs g (fun _ => 0) = 0 := by
    have := R.sp_smul (f := g) (m := fun _ => 1) (memLp_const 1) 0
    rw [zero_smul] at this
    simpa [rs] using this
  rw [this, inner_zero_right]

/-- replacing a multiplier by its restriction to the components -/
lemma Con.mask {a : ℂ → ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : R.Con f s) (h' : R.Con g t) (ha : MemLp (fun k => (a k : ℂ)) 2 (R.spec g))
    (hb : Bmr (t.indicator a)) : ⟪f, R.rs g a⟫_ℂ = ⟪f, R.rs g ((s ∩ t).indicator a)⟫_ℂ := by
  rw [h'.rs_congr ha (b := t.indicator a) fun k hk => by simp [hk]]
  conv_lhs => rw [← h.ind hs]
  rw [R.rs_inner (ind_bmr hs) hb]
  congr 2; funext k
  by_cases h1 : k ∈ s <;> by_cases h2 : k ∈ t <;> simp [h1, h2]
end Rep

/-! ### Radial cut-offs -/

/-- `1` for `| |k|² - c | ≤ a`, `0` for `| |k|² - c | ≥ b` -/
noncomputable def rcut (c a b : ℝ) (ha : 0 < a) (hab : a < b) : Cut0 where
  f k := (((⟨a, b, ha, hab⟩ : ContDiffBump c) (‖k‖ ^ 2) : ℝ) : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp ((⟨a, b, ha, hab⟩ : ContDiffBump c).contDiff.comp (contDiff_norm_sq ℝ))
  supp := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall 0 (√(|c| + b))) (isCompact_closedBall _ _) fun k hk => ?_
    rw [Function.mem_support, Ne, ofReal_eq_zero] at hk
    have h1 : ‖k‖ ^ 2 ∈ Metric.ball c b := by
      by_contra h
      exact hk ((⟨a, b, ha, hab⟩ : ContDiffBump c).zero_of_le_dist (by rw [Metric.mem_ball, not_lt] at h; exact h))
    rw [Metric.mem_ball, Real.dist_eq] at h1
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    have := abs_lt.1 h1
    linarith [le_abs_self c]

section rcut
variable {c a b : ℝ} {ha : 0 < a} {hab : a < b} {k : ℂ}
lemma rcut_one (h : |‖k‖ ^ 2 - c| ≤ a) : (rcut c a b ha hab).f k = 1 := by
  have := (⟨a, b, ha, hab⟩ : ContDiffBump c).one_of_mem_closedBall (x := ‖k‖ ^ 2) (by rw [Metric.mem_closedBall, Real.dist_eq]; exact h)
  simp only [rcut, this, ofReal_one]
lemma rcut_zero (h : b ≤ |‖k‖ ^ 2 - c|) : (rcut c a b ha hab).f k = 0 := by
  have := (⟨a, b, ha, hab⟩ : ContDiffBump c).zero_of_le_dist (x := ‖k‖ ^ 2) (by rw [Real.dist_eq]; exact h)
  simp only [rcut, this, ofReal_zero]
lemma rcut_ne (h : (rcut c a b ha hab).f k ≠ 0) : |‖k‖ ^ 2 - c| < b := by
  by_contra h'; exact h (rcut_zero (not_lt.1 h'))
lemma rcut_ne_one (h : (rcut c a b ha hab).f k = 1) : |‖k‖ ^ 2 - c| < b := rcut_ne (by rw [h]; exact one_ne_zero)
lemma rcut_eq_zero (h : (rcut c a b ha hab).f k = 0) : a < |‖k‖ ^ 2 - c| := by
  by_contra h'; rw [rcut_one (not_lt.1 h')] at h; exact one_ne_zero h
end rcut

section fields
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {f g : smAlg Ω} {m m₁ m₂ m₃ : Cut0}

lemma cl_cv (κ : 𝓢(ℂ, ℂ)) {B : ℝ} (hB : Bm B f.1) : cl P (cvs κ hB) = (R2 P).op volume κ (cl P f) := by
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

/-- an averaging identity determines the cut-off on the spectrum -/
lemma con_of_cv {c : ℂ} (h : ∀ ω, cv m.kr f.1 ω = c * f.1 ω) : (R2 P).Con (cl P f) {k | m.f k = c} := by
  obtain ⟨B, hB⟩ := smAlg.bm f
  have e : cvs m.kr hB = c • f := Subtype.ext (funext fun ω => h ω)
  have h1 : (R2 P).sp (cl P f) m.f = c • cl P f := by
    have h2 := cl_cv (P := P) m.kr hB
    rw [e, map_smul, (R2 P).op_eq_sp m.kr.integrable] at h2
    rw [h2]; congr 1; funext k; exact (m.ft_kr k).symm
  have hm : MemLp m.f 2 ((R2 P).spec (cl P f)) := by
    have h0 : Rep.Bmu m.f := ⟨m.smooth.continuous.measurable, by
      obtain ⟨C, hC⟩ := m.smooth.continuous.bounded_above_of_compact_support m.supp
      exact ⟨C, hC⟩⟩
    exact h0.memLp _
  have h1c : MemLp (fun _ : ℂ => (1 : ℂ)) 2 ((R2 P).spec (cl P f)) := memLp_const 1
  have h3 : (R2 P).sp (cl P f) (fun k => m.f k - c * 1) = 0 := by
    rw [(R2 P).sp_sub hm (h1c.const_mul c), h1, (R2 P).sp_smul h1c, (R2 P).sp_one, sub_self]
  have h4 := (R2 P).norm_sp_sq (f := cl P f) (hm.sub (h1c.const_mul c))
  have h5 : (R2 P).sp (cl P f) (m.f - fun k => c * 1) = 0 := h3
  rw [h5, norm_zero, zero_pow two_ne_zero] at h4
  have h6 := (integral_eq_zero_iff_of_nonneg (fun k => by positivity) ((hm.sub (h1c.const_mul c)).integrable_norm_pow two_ne_zero)).1 h4.symm
  filter_upwards [h6] with k hk
  have h7 : ‖m.f k - c * 1‖ ^ 2 = 0 := hk
  have h8 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h7)
  rw [mul_one, sub_eq_zero] at h8
  exact h8

lemma Rp.con (h : Rp m f) : (R2 P).Con (cl P f) {k | m.f k = 1} := con_of_cv fun ω => by rw [h, one_mul]

/-- the spectrum of a product -/
lemma con_mul (h : Rp m₁ f) (h' : Rp m₂ g) {c : ℂ} (hc : ∀ p s, m₁.f p ≠ 0 → m₂.f s ≠ 0 → m₃.f (p + s) = c) : (R2 P).Con (cl P (f * g)) {k | m₃.f k = c} := by
  obtain ⟨B, hB⟩ := smAlg.bm f
  obtain ⟨B', hB'⟩ := smAlg.bm g
  exact con_of_cv fun ω => Cut0.cv_prod m₁ m₂ m₃ hc hB hB' h h' ω

lemma con_one : (R2 P).Con (cl P (1 : smAlg Ω)) {0} := by
  have h : ∀ (a b : ℝ) (ha : 0 < a) (hab : a < b) ω, cv (rcut 0 a b ha hab).kr (1 : smAlg Ω).1 ω = 1 * (1 : smAlg Ω).1 ω := by
    intro a b ha hab ω
    have h1 := (rcut 0 a b ha hab).ft_kr 0
    rw [rcut_one (by simpa using ha.le)] at h1
    change ∫ y, (rcut 0 a b ha hab).kr y * 1 = 1 * 1
    rw [mul_one]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) h1
    simp
  have h2 : ∀ n : ℕ, ∀ᵐ k ∂((R2 P).spec (cl P (1 : smAlg Ω))), ‖k‖ ^ 2 < 2 * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    filter_upwards [con_of_cv (P := P) (h (1 / ((n : ℝ) + 1)) (2 * (1 / ((n : ℝ) + 1))) hp (by linarith))] with k hk
    have := rcut_ne_one hk
    rw [sub_zero] at this
    exact (le_abs_self _).trans_lt this
  filter_upwards [ae_all_iff.2 h2] with k hk
  have h3 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (2 * 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2
  have h4 := ge_of_tendsto' h3 fun n => (hk n).le
  have h5 : ‖k‖ = 0 := by nlinarith [norm_nonneg k, sq_nonneg ‖k‖]
  exact norm_eq_zero.1 h5
end fields
end Dodecagonal
