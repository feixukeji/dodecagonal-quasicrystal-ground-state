import Dodecagonal.Tau3

/-! # Lemma 3.1 (a) for general multipliers, and the atoms of `τ` -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace
open Rep

/-- the product symbol without the variable `i` -/
noncomputable def rst (m : Fin 4 → ℂ → ℂ) (i : Fin 4) (x : W4) : ℂ := ∏ j ∈ Finset.univ.erase i, m j (x j)
lemma prod_upd (m : Fin 4 → ℂ → ℂ) (i : Fin 4) (h : ℂ → ℂ) (x : W4) : ∏ j, Function.update m i h j (x j) = h (x i) * rst m i x := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
lemma rst_bm {m : Fin 4 → ℂ → ℂ} (hm : ∀ i, Bmu (m i)) (i : Fin 4) : BmW (rst m i) := by
  unfold rst
  generalize Finset.univ.erase i = s
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BmW.const 1
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    obtain ⟨h1, C, hC⟩ := hm j
    exact BmW.mul ⟨h1.comp (measurable_pi_apply j), C, fun x => hC _⟩ ih

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

lemma dense_incl : DenseRange (incl P) := by
  have h : (LinearMap.range (incl P).toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro m hm
    rw [Submodule.mem_orthogonal] at hm
    have h1 : ∀ s : Set Ω, MeasurableSet s → P s < ∞ → ∫ ω in s, m ω ∂P = 0 := by
      intro s hs hP
      have h2 := hm (incl P (indicatorConstLp 4 hs hP.ne (1 : ℂ))) ⟨_, rfl⟩
      have h3 : incl P (indicatorConstLp 4 hs hP.ne (1 : ℂ)) = indicatorConstLp 2 hs hP.ne (1 : ℂ) := by
        apply Lp.ext
        filter_upwards [incl_coe (indicatorConstLp 4 hs hP.ne (1 : ℂ)), indicatorConstLp_coeFn (p := 4) (hs := hs) (hμs := hP.ne) (c := (1 : ℂ)), indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hP.ne) (c := (1 : ℂ))] with ω a b c
        rw [a, b, c]
      rwa [h3, L2.inner_indicatorConstLp_one] at h2
    have h4 := Lp.ae_eq_zero_of_forall_setIntegral_eq_zero m (by norm_num) (fun s hs hP => (MemLp.integrable (q := 2) one_le_two (Lp.memLp m)).integrableOn) h1
    exact Lp.eq_zero_iff_ae_eq_zero.2 h4
  have h2 := congrArg (fun S : Submodule ℂ (Lp ℂ 2 P) => (S : Set (Lp ℂ 2 P))) h
  rw [Submodule.topologicalClosure_coe] at h2
  exact dense_iff_closure_eq.2 h2

/-- averages converge to atoms inside a fourth moment -/
lemma slot_tendsto (m : Lp ℂ 2 P) (c f : Lp ℂ 4 P) (ξ : ℂ) [ErgodicVAdd ℂ Ω P] :
    Tendsto (fun n : ℝ => ⟪m, mul4 P c ((R4 P).op (gam n) (chr ξ) f)⟫_ℂ) atTop (𝓝 ⟪m, mul4 P c (at4 ξ f)⟫_ℂ) := by
  have hn : ∀ n : ℝ, ‖(R4 P).op (gam n) (chr ξ) f‖ ≤ ‖f‖ := fun n => by
    refine (op_norm_le _ _ _).trans ?_
    simp only [chr_norm, integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one, le_refl]
  have hc : 0 < ‖c‖ * (‖f‖ + ‖at4 ξ f‖) + 1 := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, hm', b, rfl⟩ := Metric.dense_iff.1 dense_incl m (ε / 2 / (‖c‖ * (‖f‖ + ‖at4 ξ f‖) + 1)) (by positivity)
  have h1 : Tendsto (fun n : ℝ => ⟪incl P b, mul4 P c ((R4 P).op (gam n) (chr ξ) f)⟫_ℂ) atTop (𝓝 ⟪incl P b, mul4 P c (at4 ξ f)⟫_ℂ) := by
    simp only [mul4_comm c, inner_incl_mul', incl_at4]
    have : ∀ n : ℝ, incl P ((R4 P).op (gam n) (chr ξ) f) = (R2 P).op (gam n) (chr ξ) (incl P f) := fun n => incl_op' _ (chr_integrable _ _) f
    simp only [this]
    exact (tendsto_const_nhds).inner ((R2 P).tendsto_atom ξ (incl P f))
  filter_upwards [(Metric.tendsto_nhds.1 h1) (ε / 2) (by positivity)] with n h2
  rw [dist_eq_norm] at h2 ⊢
  have e : ⟪m, mul4 P c ((R4 P).op (gam n) (chr ξ) f)⟫_ℂ - ⟪m, mul4 P c (at4 ξ f)⟫_ℂ = ⟪m - incl P b, mul4 P c ((R4 P).op (gam n) (chr ξ) f - at4 ξ f)⟫_ℂ + (⟪incl P b, mul4 P c ((R4 P).op (gam n) (chr ξ) f)⟫_ℂ - ⟪incl P b, mul4 P c (at4 ξ f)⟫_ℂ) := by
    rw [map_sub, inner_sub_right, inner_sub_left, inner_sub_left]; ring
  rw [e]
  have h3 : ‖⟪m - incl P b, mul4 P c ((R4 P).op (gam n) (chr ξ) f - at4 ξ f)⟫_ℂ‖ ≤ ε / 2 := by
    have h4 : ‖m - incl P b‖ ≤ ε / 2 / (‖c‖ * (‖f‖ + ‖at4 ξ f‖) + 1) := by
      rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.1 hm').le
    have h5 : ‖mul4 P c ((R4 P).op (gam n) (chr ξ) f - at4 ξ f)‖ ≤ ‖c‖ * (‖f‖ + ‖at4 ξ f‖) + 1 := by
      refine (mul4_norm_le _ _).trans ?_
      have := (norm_sub_le ((R4 P).op (gam n) (chr ξ) f) (at4 ξ f)).trans (add_le_add_left (hn n) _)
      nlinarith [norm_nonneg c]
    calc _ ≤ _ := norm_inner_le_norm _ _
      _ ≤ ε / 2 / (‖c‖ * (‖f‖ + ‖at4 ξ f‖) + 1) * (‖c‖ * (‖f‖ + ‖at4 ξ f‖) + 1) := mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  calc _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h3 h2
    _ = ε := by ring

/-- the fourth moment as a function of one factor -/
lemma exists_slot (b : Fin 4 → Lp ℂ 4 P) (i : Fin 4) : ∃ (m : Lp ℂ 2 P) (c : Lp ℂ 4 P), ∀ b', ∫ ω, ∏ j, Function.update b i b' j ω ∂P = ⟪m, mul4 P c b'⟫_ℂ := by
  have key : ∀ (c1 c2 c3 b' : Lp ℂ 4 P), ⟪mul4 P (star c1) (star c2), mul4 P c3 b'⟫_ℂ = ∫ ω, c1 ω * c2 ω * c3 ω * b' ω ∂P := by
    intro c1 c2 c3 b'
    rw [inner2]
    refine integral_congr_ae ?_
    filter_upwards [mul4_coe (star c1) (star c2), mul4_coe c3 b', star_coe c1, star_coe c2] with ω h1 h2 h3 h4
    rw [h1, h2, h3, h4, map_mul, conj_conj, conj_conj]; ring
  fin_cases i
  · refine ⟨mul4 P (star (b 1)) (star (b 2)), b 3, fun b' => ?_⟩
    rw [key]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [Fin.prod_univ_four, Function.update]; ring
  · refine ⟨mul4 P (star (b 0)) (star (b 2)), b 3, fun b' => ?_⟩
    rw [key]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [Fin.prod_univ_four, Function.update]; ring
  · refine ⟨mul4 P (star (b 0)) (star (b 1)), b 3, fun b' => ?_⟩
    rw [key]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [Fin.prod_univ_four, Function.update]; ring
  · refine ⟨mul4 P (star (b 0)) (star (b 1)), b 2, fun b' => ?_⟩
    rw [key]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [Fin.prod_univ_four, Function.update]

variable [ErgodicVAdd ℂ Ω P] {f : Lp ℂ 4 P} {G : Set (ℂ × ℂ)}

/-- the fourth moment of the factors `b i` is the integral of the product symbol -/
def Sym (S : SheetDec f G) (b : Fin 4 → Lp ℂ 4 P) (m : Fin 4 → ℂ → ℂ) : Prop :=
  ∫ ω, ∏ i, b i ω ∂P = Quad S fun x => ∏ i, m i (x i)

lemma Sym.op (S : SheetDec f G) {b : Fin 4 → Lp ℂ 4 P} {m : Fin 4 → ℂ → ℂ} (hm : ∀ i, Bmu (m i)) (i : Fin 4)
    (h : ∀ y, Sym S (Function.update b i ((R4 P).U y f)) (Function.update m i (ex y))) {ν : Measure ℂ} [SFinite ν] {w : ℂ → ℂ} (hw : Integrable w ν) :
    Sym S (Function.update b i ((R4 P).op ν w f)) (Function.update m i (ft ν w)) := by
  obtain ⟨M, K, h1, h2, h3⟩ := exists_tau S
  obtain ⟨u, c, hu⟩ := exists_slot b i
  have hr := rst_bm hm i
  have hft : BmW fun x : W4 => ft ν w (x i) := ⟨((ft_continuous hw).comp (continuous_apply i)).measurable, _, fun x => ft_norm_le _⟩
  have hex : ∀ y, BmW fun x : W4 => ex y (x i) := fun y => ⟨((ex_continuous y).comp (continuous_apply i)).measurable, 1, fun x => (ex_norm _ _).le⟩
  unfold Sym at h ⊢
  simp only [prod_upd] at h ⊢
  rw [← h3 _ (hft.mul hr), hu]
  have h4 : ∀ y, ⟪u, mul4 P c ((R4 P).U y f)⟫_ℂ = ∫ x, ex y (x i) * (rst m i x * K x) ∂M := fun y => by
    rw [← hu, h y, ← h3 _ ((hex y).mul hr)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have h5 : ⟪u, mul4 P c ((R4 P).op ν w f)⟫_ℂ = ∫ y, w y * ⟪u, mul4 P c ((R4 P).U y f)⟫_ℂ ∂ν := by
    have := ContinuousLinearMap.integral_comp_comm ((innerSL ℂ u).comp (mul4 P c)) ((R4 P).op_integrable hw f)
    rw [Rep.op]
    refine Eq.trans this.symm (integral_congr_ae (Eventually.of_forall fun y => ?_))
    simp only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply, smul_eq_mul]
  rw [h5]
  simp only [h4, ← integral_const_mul]
  have hrK := hr.int h2
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    have : ∀ y, w y * (ex y (x i) * (rst m i x * K x)) = w y * cexp (⟪x i, y⟫_ℝ * I) * (rst m i x * K x) := fun y => by rw [ex]; ring
    simp only [this]
    rw [integral_mul_const, ft]; ring
  · have h6 := hw.mul_prod hrK
    have h7 : Continuous fun p : ℂ × W4 => ex p.1 (p.2 i) := by unfold ex; fun_prop
    refine (h6.bdd_mul (c := 1) h7.aestronglyMeasurable (Eventually.of_forall fun p => (ex_norm _ _).le)).congr (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]; ring

lemma Sym.at4 (S : SheetDec f G) {b : Fin 4 → Lp ℂ 4 P} {m : Fin 4 → ℂ → ℂ} (hm : ∀ i, Bmu (m i)) (i : Fin 4) (ξ : ℂ)
    (h : ∀ n : ℝ, Sym S (Function.update b i ((R4 P).op (gam n) (chr ξ) f)) (Function.update m i (ft (gam n) (chr ξ)))) :
    Sym S (Function.update b i (Dodecagonal.at4 ξ f)) (Function.update m i fun k => (prof₀ ξ k : ℂ)) := by
  obtain ⟨M, K, h1, h2, h3⟩ := exists_tau S
  obtain ⟨u, c, hu⟩ := exists_slot b i
  have hr := rst_bm hm i
  have hp : BmW fun x : W4 => (prof₀ ξ (x i) : ℂ) := ⟨measurable_ofReal.comp ((prof₀_measurable ξ).comp (measurable_pi_apply i)), 1, fun x => by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (prof₀_nonneg _ _)]; exact prof₀_le _ _⟩
  have hpn : ∀ n, BmW fun x : W4 => (prof ξ n (x i) : ℂ) := fun n => ⟨measurable_ofReal.comp ((prof_continuous ξ n).measurable.comp (measurable_pi_apply i)), 1, fun x => by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (prof_pos _ _ _).le]; exact prof_le _ _ _⟩
  unfold Sym at h ⊢
  simp only [prod_upd, ft_gam_prof] at h ⊢
  rw [← h3 _ (hp.mul hr), hu]
  have l1 := slot_tendsto u c f ξ
  have l2 : ∀ n, ⟪u, mul4 P c ((R4 P).op (gam n) (chr ξ) f)⟫_ℂ = ∫ x, (prof ξ n (x i) : ℂ) * (rst m i x * K x) ∂M := fun n => by
    rw [← hu, h n, ← h3 _ ((hpn n).mul hr)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  simp only [l2] at l1
  refine tendsto_nhds_unique l1 ?_
  have hrK := hr.int h2
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖rst m i x * K x‖) (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_) hrK.norm (Eventually.of_forall fun x => ?_)
  · exact ((hpn n).int hrK).aestronglyMeasurable
  · rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (prof_pos _ _ _).le]; exact prof_le _ _ _
  · have := ((continuous_ofReal.tendsto _).comp (prof_tendsto ξ (x i))).mul_const (rst m i x * K x)
    simp only [mul_assoc]; exact this

lemma sym_base (hr : star f = f) (S : SheetDec f G) (y : W4) : Sym S (fun i => (R4 P).U (y i) f) fun i => ex (y i) := by
  have : (fun x : W4 => ∏ i, ex (y i) (x i)) = gx L4 y := by
    funext x
    simp only [ex, ← Complex.exp_sum]
    rw [gx, L4_apply]; push_cast; rw [Finset.sum_mul]
  rw [Sym, this, Quad_prod hr S y]

open Classical in
lemma ite_insert {β : Type*} (s : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ s) (A B : Fin 4 → β) :
    (fun i => if i ∈ insert j s then A i else B i) = Function.update (fun i => if i ∈ s then A i else B i) j (A j) := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [h]

open Classical in
lemma ite_upd {β γ : Type*} (s : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ s) (A : Fin 4 → β) (y : Fin 4 → γ) (B : Fin 4 → γ → β) (z : γ) :
    (fun i => if i ∈ s then A i else B i (Function.update y j z i)) = Function.update (fun i => if i ∈ s then A i else B i (y i)) j (B j z) := by
  funext i
  by_cases h : i = j
  · subst h; simp [hj]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

open Classical in
lemma sym_ops (hr : star f = f) (S : SheetDec f G) (ν : Fin 4 → Measure ℂ) [∀ i, SFinite (ν i)] {w : Fin 4 → ℂ → ℂ} (hw : ∀ i, Integrable (w i) (ν i)) (s : Finset (Fin 4)) :
    ∀ y : W4, Sym S (fun i => if i ∈ s then (R4 P).op (ν i) (w i) f else (R4 P).U (y i) f) fun i => if i ∈ s then ft (ν i) (w i) else ex (y i) := by
  induction s using Finset.induction_on with
  | empty => intro y; simpa using sym_base hr S y
  | insert j s hj ih =>
    intro y
    have h1 := Sym.op S (b := fun i => if i ∈ s then (R4 P).op (ν i) (w i) f else (R4 P).U (y i) f) (m := fun i => if i ∈ s then ft (ν i) (w i) else ex (y i)) (i := j) ?_ ?_ (hw j)
    · rwa [← ite_insert s j hj (fun i => (R4 P).op (ν i) (w i) f) (fun i => (R4 P).U (y i) f), ← ite_insert s j hj (fun i => ft (ν i) (w i)) (fun i => ex (y i))] at h1
    · intro i
      split_ifs
      · exact ⟨(ft_continuous (hw i)).measurable, _, fun k => ft_norm_le k⟩
      · exact ⟨(ex_continuous _).measurable, 1, fun k => (ex_norm _ _).le⟩
    · intro z
      have h2 := ih (Function.update y j z)
      rw [ite_upd s j hj _ y (fun _ z => (R4 P).U z f), ite_upd s j hj _ y (fun _ z => ex z)] at h2
      exact h2

/-- **Lemma 3.1 (a)** for all multipliers which are Fourier transforms of integrable kernels -/
theorem Quad_mult (hr : star f = f) (S : SheetDec f G) (ν : Fin 4 → Measure ℂ) [∀ i, SFinite (ν i)] {w : Fin 4 → ℂ → ℂ} (hw : ∀ i, Integrable (w i) (ν i)) :
    ∫ ω, ∏ i, (R4 P).op (ν i) (w i) f ω ∂P = Quad S fun x => ∏ i, ft (ν i) (w i) (x i) := by
  have := sym_ops hr S ν hw Finset.univ 0
  simpa only [Finset.mem_univ, if_true, Sym] using this

open Classical in
lemma sym_at4 (hr : star f = f) (S : SheetDec f G) (ξ : W4) (s : Finset (Fin 4)) :
    ∀ n : Fin 4 → ℝ, Sym S (fun i => if i ∈ s then at4 (ξ i) f else (R4 P).op (gam (n i)) (chr (ξ i)) f) fun i => if i ∈ s then (fun k => (prof₀ (ξ i) k : ℂ)) else ft (gam (n i)) (chr (ξ i)) := by
  induction s using Finset.induction_on with
  | empty => intro n; simpa [Sym] using Quad_mult hr S (fun i => gam (n i)) (fun i => chr_integrable _ (ξ i))
  | insert j s hj ih =>
    intro n
    have h1 := Sym.at4 S (b := fun i => if i ∈ s then at4 (ξ i) f else (R4 P).op (gam (n i)) (chr (ξ i)) f) (m := fun i => if i ∈ s then (fun k => (prof₀ (ξ i) k : ℂ)) else ft (gam (n i)) (chr (ξ i))) (i := j) ?_ (ξ j) ?_
    · rwa [← ite_insert s j hj (fun i => at4 (ξ i) f) (fun i => (R4 P).op (gam (n i)) (chr (ξ i)) f), ← ite_insert s j hj (fun i k => (prof₀ (ξ i) k : ℂ)) (fun i => ft (gam (n i)) (chr (ξ i)))] at h1
    · intro i
      split_ifs
      · exact ⟨measurable_ofReal.comp (prof₀_measurable _), 1, fun k => by
          rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (prof₀_nonneg _ _)]; exact prof₀_le _ _⟩
      · exact ⟨(ft_continuous (chr_integrable _ _)).measurable, _, fun k => ft_norm_le k⟩
    · intro z
      have h2 := ih (Function.update n j z)
      rw [ite_upd s j hj _ n (fun i z => (R4 P).op (gam z) (chr (ξ i)) f), ite_upd s j hj _ n (fun i z => ft (gam z) (chr (ξ i)))] at h2
      exact h2

/-- the atoms of `τ` -/
theorem Quad_point (hr : star f = f) (S : SheetDec f G) (ξ : W4) :
    Quad S (({ξ} : Set W4).indicator fun _ => 1) = ∫ ω, ∏ i, at4 (ξ i) f ω ∂P := by
  have h := sym_at4 hr S ξ Finset.univ 0
  simp only [Finset.mem_univ, if_true, Sym] at h
  rw [h]
  congr 1
  funext x
  by_cases hx : x = ξ
  · subst hx; simp [prof₀]
  · have : ∃ i, x i ≠ ξ i := Function.ne_iff.1 hx
    obtain ⟨i, hi⟩ := this
    rw [Set.indicator_of_notMem (by simpa using hx), Finset.prod_eq_zero (Finset.mem_univ i)]
    rw [prof₀_of_ne hi]; simp
end
end Dodecagonal
