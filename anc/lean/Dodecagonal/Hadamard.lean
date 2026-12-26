import Mathlib

/-! # Hadamard's lemma for submersions, and its version for a product of two functions -/

namespace Dodecagonal
open Filter Topology MeasureTheory Set
open scoped ContDiff

/-- `f` is smooth in a neighbourhood of `p` -/
def Sm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (p : E) : Prop := ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x

section
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {p : E}

lemma smC {f : E → F} (h : ContDiff ℝ ∞ f) : Sm f p := Eventually.of_forall fun _ => h.contDiffAt
lemma Sm.at {f : E → F} (h : Sm f p) : ContDiffAt ℝ ∞ f p := h.self_of_nhds
lemma Sm.add {f g : E → F} (h : Sm f p) (h' : Sm g p) : Sm (fun x => f x + g x) p := by filter_upwards [h, h'] with x a b using a.add b
lemma Sm.sub {f g : E → F} (h : Sm f p) (h' : Sm g p) : Sm (fun x => f x - g x) p := by filter_upwards [h, h'] with x a b using a.sub b
lemma Sm.smul {f : E → ℝ} {g : E → F} (h : Sm f p) (h' : Sm g p) : Sm (fun x => f x • g x) p := by filter_upwards [h, h'] with x a b using a.smul b
lemma Sm.comp {f : E → F} {g : F → G} (h : Sm f p) (h' : Sm g (f p)) : Sm (fun x => g (f x)) p := by
  have h1 := h.at.continuousAt.eventually h'
  filter_upwards [h, h1] with x a b using ContDiffAt.comp x b a

/-- Hadamard's lemma in coordinates, global version -/
lemma had_coord [CompleteSpace F] {f : G × H → F} (hf : ContDiff ℝ ∞ f) (h0 : ∀ y, f (0, y) = 0) :
    ∃ A : G × H → (G →L[ℝ] F), ContDiff ℝ ∞ A ∧ ∀ x y, f (x, y) = A (x, y) x := by
  set D : (G × H) × ℝ → (G →L[ℝ] F) := fun z => (fderiv ℝ f (z.2 • z.1.1, z.1.2)).comp (ContinuousLinearMap.inl ℝ G H) with hD
  have hDs : ContDiff ℝ ∞ D := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have h2 : ContDiff ℝ ∞ fun z : (G × H) × ℝ => (z.2 • z.1.1, z.1.2) := by fun_prop
    exact (h1.comp h2).clm_comp contDiff_const
  refine ⟨fun z => ∫ t in (0 : ℝ)..1, D (z, t), ContDiff.parametric_intervalIntegral hDs, fun x y => ?_⟩
  have hc : Continuous fun t : ℝ => D ((x, y), t) := hDs.continuous.comp (by fun_prop)
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (t • x, y)) (D ((x, y), t) x) t := fun t => by
    have h4 : HasDerivAt (fun t : ℝ => ((t • x, y) : G × H)) (x, 0) t := by
      have := ((hasDerivAt_id t).smul_const x).prodMk (hasDerivAt_const t y)
      simpa using this
    have h5 := ((hf.differentiable (by simp)) (t • x, y)).hasFDerivAt.comp_hasDerivAt t h4
    have e : D ((x, y), t) x = (fderiv ℝ f (t • x, y)) (x, 0) := by simp [hD]
    rw [e]; exact h5
  have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => h3 t) ((hc.clm_apply continuous_const).intervalIntegrable _ _)
  rw [one_smul, zero_smul, h0, sub_zero] at h6
  rw [← h6, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]

/-- division by a product, in coordinates -/
lemma had2_coord [CompleteSpace F] {f : (G × ℝ × ℝ) × H → F} (hf : ContDiff ℝ ∞ f) (h0 : ∀ u w y, u * w = 0 → f ((0, u, w), y) = 0) :
    ∃ (A : (G × ℝ × ℝ) × H → (G →L[ℝ] F)) (B : (G × ℝ × ℝ) × H → F), ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧ ∀ x u w y, f ((x, u, w), y) = A ((x, u, w), y) x + (u * w) • B ((x, u, w), y) := by
  -- first the variable `x`
  obtain ⟨A, hA, eA⟩ := had_coord (f := fun z : G × (ℝ × ℝ) × H => f ((z.1, z.2.1), z.2.2) - f ((0, z.2.1), z.2.2)) ((hf.comp (by fun_prop)).sub (hf.comp (by fun_prop))) (fun y => by simp)
  obtain ⟨B, hB, eB⟩ := had_coord (f := fun z : ℝ × ℝ × H => f ((0, z.1, z.2.1), z.2.2)) (hf.comp (by fun_prop)) (fun y => h0 _ _ _ (by simp))
  have hg0 : ∀ u y, B (u, 0, y) 1 = 0 := by
    intro u y
    have h1 : ∀ u : ℝ, u ≠ 0 → B (u, 0, y) 1 = 0 := fun u hu => by
      have h2 := eB u (0, y)
      have h3 : B (u, 0, y) u = u • B (u, 0, y) 1 := by rw [← map_smul]; simp
      rw [h3] at h2
      have h4 : u • B (u, 0, y) 1 = 0 := by rw [← h2]; exact h0 _ _ _ (by simp)
      exact (smul_eq_zero.1 h4).resolve_left hu
    have hc : Continuous fun u : ℝ => B (u, 0, y) 1 := (hB.continuous.comp (by fun_prop)).clm_apply continuous_const
    have hd : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
    exact congrFun (hc.ext_on hd continuous_const fun u hu => h1 u hu) u
  obtain ⟨C, hC, eC⟩ := had_coord (f := fun z : ℝ × ℝ × H => B (z.2.1, z.1, z.2.2) 1) ((hB.comp (by fun_prop)).clm_apply contDiff_const) (fun y => hg0 _ _)
  refine ⟨fun z => A (z.1.1, z.1.2, z.2), fun z => C (z.1.2.2, z.1.2.1, z.2) 1, hA.comp (by fun_prop), (hC.comp (by fun_prop)).clm_apply contDiff_const, fun x u w y => ?_⟩
  have h1 := eA x ((u, w), y)
  have h2 := eB u (w, y)
  have h3 := eC w (u, y)
  have h4 : ∀ (L : ℝ →L[ℝ] F) (r : ℝ), L r = r • L 1 := fun L r => by rw [← map_smul]; simp
  rw [h4] at h2 h3
  rw [h4 (C _)] at h3
  rw [mul_smul]
  change f ((x, u, w), y) = A (x, (u, w), y) x + u • (w • C (w, u, y) 1)
  have h3' : B (u, w, y) 1 = w • C (w, u, y) 1 := by rw [one_smul] at h3; exact h3
  rw [← h1, ← h3', ← h2]; abel
end

section
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
variable {p : E}

/-- a submersion is a coordinate projection in suitable smooth coordinates -/
lemma straighten {v : E → H} (hv : Sm v p) (hs : Function.Surjective (fderiv ℝ v p)) : ∃ (K : Submodule ℝ E) (Φ : E → H × K) (Ψ : H × K → E), Sm Φ p ∧ Sm Ψ (Φ p) ∧
    (∀ x, (Φ x).1 = v x) ∧ (∀ᶠ x in 𝓝 p, Ψ (Φ x) = x) ∧ ∀ᶠ z in 𝓝 (Φ p), Φ (Ψ z) = z := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set L := fderiv ℝ v p with hL
  set K := LinearMap.ker (L : E →ₗ[ℝ] H) with hK
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective K.subtype (LinearMap.ker_eq_bot.2 K.injective_subtype)
  have hπ' : ∀ k : K, π k = k := fun k => LinearMap.congr_fun hπ k
  set π' : E →L[ℝ] K := LinearMap.toContinuousLinearMap π
  have hbij : Function.Bijective ((L.prod π' : E →L[ℝ] H × K) : E →ₗ[ℝ] H × K) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun e he => ?_
      have h1 : L e = 0 := congrArg Prod.fst he
      have h2 : π e = 0 := congrArg Prod.snd he
      have h3 := hπ' ⟨e, h1⟩
      rw [h2] at h3
      exact (congrArg Subtype.val h3).symm
    · rintro ⟨h, k⟩
      obtain ⟨e, he⟩ := hs h
      refine ⟨e + (k - π e : K), Prod.ext ?_ ?_⟩
      · change L (e + (k - π e : K)) = h
        have : L ((k - π e : K) : E) = 0 := (k - π e).2
        rw [map_add, this, add_zero, he]
      · change π (e + (k - π e : K)) = k
        rw [map_add, hπ']; abel
  set T : E ≃L[ℝ] H × K := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv with hT
  have hTc : (T : E →L[ℝ] H × K) = L.prod π' := by ext x <;> rfl
  set Φ : E → H × K := fun x => (v x, π' x) with hΦ
  have hΦs : Sm Φ p := by filter_upwards [hv] with x hx using hx.prodMk π'.contDiff.contDiffAt
  have hd : ∀ᶠ x in 𝓝 p, HasFDerivAt Φ ((fderiv ℝ v x).prod π') x := by
    filter_upwards [hv] with x hx using (hx.differentiableAt (by simp)).hasFDerivAt.prodMk π'.hasFDerivAt
  have hdp : HasFDerivAt Φ (T : E →L[ℝ] H × K) p := by rw [hTc]; exact hd.self_of_nhds
  have hinv : ∀ᶠ x in 𝓝 p, ∃ T' : E ≃L[ℝ] H × K, (T' : E →L[ℝ] H × K) = (fderiv ℝ v x).prod π' := by
    have h1 : ContinuousAt (fun x => (fderiv ℝ v x).prod π') p := by
      have h2 : ContinuousAt (fderiv ℝ v) p := (hv.at.fderiv_right (m := 0) (by simp)).continuousAt
      have h3 : Continuous fun A : E →L[ℝ] H => A.prod π' := by
        have : (fun A : E →L[ℝ] H => A.prod π') = fun A => ContinuousLinearMap.prodₗᵢ ℝ (A, π') := rfl
        rw [this]; exact (LinearIsometryEquiv.continuous _).comp (by fun_prop)
      exact h3.continuousAt.comp h2
    have h4 : range ((↑) : (E ≃L[ℝ] H × K) → E →L[ℝ] H × K) ∈ 𝓝 ((fderiv ℝ v p).prod π') := by rw [← hL, ← hTc]; exact ContinuousLinearEquiv.nhds T
    filter_upwards [h1 h4] with x hx using hx
  set e := hΦs.at.toOpenPartialHomeomorph Φ hdp (by simp) with he
  have hp : p ∈ e.source := hΦs.at.mem_toOpenPartialHomeomorph_source hdp (by simp)
  have ht : Φ p ∈ e.target := hΦs.at.image_mem_toOpenPartialHomeomorph_target hdp (by simp)
  have hsym : e.symm (Φ p) = p := e.left_inv hp
  have hct : Tendsto e.symm (𝓝 (Φ p)) (𝓝 p) := by
    have := (e.continuousAt_symm ht)
    rw [ContinuousAt, hsym] at this; exact this
  refine ⟨K, Φ, e.symm, hΦs, ?_, fun x => rfl, ?_, ?_⟩
  · filter_upwards [hct.eventually hd, hct.eventually hinv, hct.eventually hΦs, e.open_target.mem_nhds ht] with z h1 ⟨T', h2⟩ h3 h4
    refine e.contDiffAt_symm h4 (f₀' := T') ?_ h3
    rw [h2]; exact h1
  · filter_upwards [e.open_source.mem_nhds hp] with x hx using e.left_inv hx
  · filter_upwards [e.open_target.mem_nhds ht] with z hz using e.right_inv hz

/-- cut off a function which is smooth near a point -/
lemma cut_off {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} (hf : Sm f p) {Q : E → Prop} (hQ : ∀ᶠ x in 𝓝 p, Q x → f x = 0) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ (∀ᶠ x in 𝓝 p, g x = f x) ∧ ∀ x, Q x → g x = 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hf.and hQ)
  set χ : ContDiffBump p := ⟨ε / 4, ε / 2, by positivity, by linarith⟩ with hχ
  have hts : ∀ x, x ∈ tsupport χ → ContDiffAt ℝ ∞ f x ∧ (Q x → f x = 0) := fun x hx => by
    rw [χ.tsupport_eq] at hx
    exact hb (Metric.closedBall_subset_ball (by simp only [hχ]; linarith) hx)
  refine ⟨fun x => χ x • f x, ?_, ?_, fun x hx => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · exact χ.contDiffAt.smul (hts x hx).1
    · have : (fun x => χ x • f x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · filter_upwards [χ.eventuallyEq_one] with x hx
    rw [hx, Pi.one_apply, one_smul]
  · change χ x • f x = 0
    by_cases hx' : x ∈ tsupport χ
    · rw [(hts x hx').2 hx, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx', zero_smul]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [CompleteSpace F]

/-- **Hadamard's lemma**: a smooth function which vanishes on the zero set of a submersion `v` is `A(x) v(x)` with smooth `A`. -/
theorem hadamard {v : E → H} (hv : Sm v p) (h0 : v p = 0) (hs : Function.Surjective (fderiv ℝ v p)) {f : E → F} (hf : Sm f p) (hz : ∀ᶠ x in 𝓝 p, v x = 0 → f x = 0) :
    ∃ A : E → (H →L[ℝ] F), Sm A p ∧ ∀ᶠ x in 𝓝 p, f x = A x (v x) := by
  obtain ⟨K, Φ, Ψ, hΦ, hΨ, e1, e2, e3⟩ := straighten hv hs
  have hp : Ψ (Φ p) = p := e2.self_of_nhds
  have hct : Tendsto Ψ (𝓝 (Φ p)) (𝓝 p) := by have := hΨ.at.continuousAt; rw [ContinuousAt, hp] at this; exact this
  obtain ⟨g, g1, g2, g3⟩ := cut_off (f := fun z => f (Ψ z)) (p := Φ p) (hΨ.comp (by rw [hp]; exact hf)) (Q := fun z => z.1 = 0) (by
    filter_upwards [hct.eventually hz, e3] with z h1 h2 h3
    exact h1 (by rw [← e1, h2, h3]))
  obtain ⟨A, hA, eA⟩ := had_coord g1 fun y => g3 (0, y) rfl
  refine ⟨fun x => A (Φ x), hΦ.comp (smC hA), ?_⟩
  filter_upwards [e2, hΦ.at.continuousAt.eventually g2] with x h1 h2
  have h3 := eA (Φ x).1 (Φ x).2
  rw [Prod.mk.eta, h2, h1, e1] at h3
  exact h3

/-- division by a product: `f` vanishes where `v = 0` and `u w = 0` -/
theorem hadamard2 {v : E → G} {u w : E → ℝ} (hv : Sm v p) (hu : Sm u p) (hw : Sm w p) (hs : Function.Surjective (fderiv ℝ (fun x => (v x, u x, w x)) p)) {f : E → F} (hf : Sm f p)
    (hz : ∀ᶠ x in 𝓝 p, v x = 0 → u x * w x = 0 → f x = 0) :
    ∃ (A : E → (G →L[ℝ] F)) (B : E → F), Sm A p ∧ Sm B p ∧ ∀ᶠ x in 𝓝 p, f x = A x (v x) + (u x * w x) • B x := by
  obtain ⟨K, Φ, Ψ, hΦ, hΨ, e1, e2, e3⟩ := straighten (v := fun x => (v x, u x, w x)) (by filter_upwards [hv, hu, hw] with x a b c using a.prodMk (b.prodMk c)) hs
  have hp : Ψ (Φ p) = p := e2.self_of_nhds
  have hct : Tendsto Ψ (𝓝 (Φ p)) (𝓝 p) := by have := hΨ.at.continuousAt; rw [ContinuousAt, hp] at this; exact this
  obtain ⟨g, g1, g2, g3⟩ := cut_off (f := fun z => f (Ψ z)) (p := Φ p) (hΨ.comp (by rw [hp]; exact hf)) (Q := fun z => z.1.1 = 0 ∧ z.1.2.1 * z.1.2.2 = 0) (by
    filter_upwards [hct.eventually hz, e3] with z h1 h2 h3
    have h4 := e1 (Ψ z)
    rw [h2] at h4
    rw [h4] at h3
    exact h1 h3.1 h3.2)
  obtain ⟨A, B, hA, hB, eA⟩ := had2_coord g1 fun u w y h => g3 ((0, u, w), y) ⟨rfl, h⟩
  refine ⟨fun x => A (Φ x), fun x => B (Φ x), hΦ.comp (smC hA), hΦ.comp (smC hB), ?_⟩
  filter_upwards [e2, hΦ.at.continuousAt.eventually g2] with x h1 h2
  have h3 := eA (Φ x).1.1 (Φ x).1.2.1 (Φ x).1.2.2 (Φ x).2
  change g (Φ x) = A (Φ x) (Φ x).1.1 + ((Φ x).1.2.1 * (Φ x).1.2.2) • B (Φ x) at h3
  rw [h2, h1, e1] at h3
  exact h3
end
end Dodecagonal
