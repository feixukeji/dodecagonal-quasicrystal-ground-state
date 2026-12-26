import Dodecagonal.Torus

/-! # Spatial averages of quasiperiodic functions equal averages over the torus -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex UnitAddTorus
open scoped ENNReal InnerProductSpace

namespace Flow
variable {d : Type*} [Fintype d] {b : d → ℂ}

/-- Gaussian spatial average along the orbit of `l` -/
noncomputable def savg (l : Flow b) (r : ℝ) (h : C(UnitAddTorus d, ℂ)) : ℂ := ∫ x, h ((x +ᵥ l : Flow b) : UnitAddTorus d) ∂(gam r)
noncomputable def tavg (b : d → ℂ) (h : C(UnitAddTorus d, ℂ)) : ℂ := ∫ m : Flow b, h m ∂(haar b)

lemma savg_cont (l : Flow b) (h : C(UnitAddTorus d, ℂ)) : Continuous fun x : ℂ => h ((x +ᵥ l : Flow b) : UnitAddTorus d) := by
  have h1 : Continuous fun x : ℂ => (x +ᵥ l : Flow b) := continuous_id.vadd continuous_const
  exact h.continuous.comp h1

lemma savg_int (l : Flow b) (r : ℝ) (h : C(UnitAddTorus d, ℂ)) :
    Integrable (fun x : ℂ => h ((x +ᵥ l : Flow b) : UnitAddTorus d)) (gam r) :=
  Integrable.of_bound (C := ‖h‖) (savg_cont l h).aestronglyMeasurable (Eventually.of_forall fun x => h.norm_coe_le_norm _)

lemma tavg_int (h : C(UnitAddTorus d, ℂ)) : Integrable (fun m : Flow b => h m) (haar b) := by
  have hc : Continuous fun l : Flow b => h l := h.continuous
  exact Integrable.of_bound (C := ‖h‖) hc.aestronglyMeasurable (Eventually.of_forall fun x => h.norm_coe_le_norm _)

lemma savg_ch (l : Flow b) (r : ℝ) (n : d → ℤ) :
    savg l r (mFourier n) = (Real.exp (-(r ^ 2 * ‖kv b n‖ ^ 2 / 2)) : ℝ) * ch n l := by
  have e : ∀ x : ℂ, mFourier n ((x +ᵥ l : Flow b) : UnitAddTorus d) = 1 * cexp ((⟪kv b n, x⟫_ℝ : ℂ) * I) * ch n l := by
    intro x; rw [one_mul]; exact ch_vadd n x l
  rw [savg]; simp only [e]
  rw [integral_mul_const, ← ft_gam]; rfl

/-- **Equidistribution.** For rationally independent frequencies the spatial averages of a continuous
quasiperiodic function converge to the average over the torus. -/
theorem tendsto_savg (hb : ∀ n : d → ℤ, kv b n = 0 → n = 0) (l : Flow b) (h : C(UnitAddTorus d, ℂ)) :
    Tendsto (fun r => savg l r h) atTop (𝓝 (tavg b h)) := by
  have h1 : ∀ p ∈ Submodule.span ℂ (Set.range (mFourier (d := d))), Tendsto (fun r => savg l r p) atTop (𝓝 (tavg b p)) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨n, rfl⟩ := hp
      have e : tavg b (mFourier n) = if n = 0 then 1 else 0 := integral_ch n
      rw [e]
      simp only [savg_ch]
      by_cases hn : n = 0
      · subst hn; simp [kv_zero, ch_zero]
      · rw [if_neg hn]
        have hk : 0 < ‖kv b n‖ ^ 2 / 2 := by
          have := norm_pos_iff.2 fun h0 => hn (hb n h0)
          positivity
        have h2 : Tendsto (fun r : ℝ => r ^ 2 * (‖kv b n‖ ^ 2 / 2)) atTop atTop :=
          (tendsto_pow_atTop two_ne_zero).atTop_mul_const hk
        have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2)
        have h4 := ((Complex.continuous_ofReal.tendsto 0).comp h3).mul_const (ch n l)
        rw [ofReal_zero, zero_mul] at h4
        refine h4.congr fun r => ?_
        simp only [Function.comp]
        congr 4; ring
    | zero =>
      change Tendsto (fun r : ℝ => ∫ _x : ℂ, (0 : ℂ) ∂(gam r)) atTop (𝓝 (∫ _m : Flow b, (0 : ℂ) ∂(haar b)))
      simp
    | add p p' _ _ h2 h3 =>
      have e1 : tavg b (p + p') = tavg b p + tavg b p' := integral_add (tavg_int p) (tavg_int p')
      rw [e1]
      exact (h2.add h3).congr fun r => (integral_add (savg_int l r p) (savg_int l r p')).symm
    | smul c p _ h2 =>
      have e1 : tavg b (c • p) = c * tavg b p := integral_const_mul c _
      rw [e1]
      exact (h2.const_mul c).congr fun r => (integral_const_mul c _).symm
  have h2 : h ∈ closure (Submodule.span ℂ (Set.range (mFourier (d := d))) : Set C(UnitAddTorus d, ℂ)) := by
    have := span_mFourier_closure_eq_top (d := d)
    rw [← Submodule.topologicalClosure_coe, this]; trivial
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.1 h2 (ε / 3) (by positivity)
  rw [dist_eq_norm] at hd
  filter_upwards [Metric.tendsto_nhds.1 (h1 p hp) (ε / 3) (by positivity)] with r hr
  have a1 : ‖savg l r h - savg l r p‖ ≤ ‖h - p‖ := by
    rw [savg, savg, ← integral_sub (savg_int l r h) (savg_int l r p)]
    have := norm_integral_le_of_norm_le_const (μ := gam r) (C := ‖h - p‖)
      (f := fun x : ℂ => h ((x +ᵥ l : Flow b) : UnitAddTorus d) - p ((x +ᵥ l : Flow b) : UnitAddTorus d))
      (Eventually.of_forall fun x => (h - p).norm_coe_le_norm _)
    simpa using this
  have a2 : ‖tavg b p - tavg b h‖ ≤ ‖h - p‖ := by
    rw [tavg, tavg, ← integral_sub (tavg_int p) (tavg_int h), norm_sub_rev h p]
    have := norm_integral_le_of_norm_le_const (μ := haar b) (C := ‖p - h‖) (f := fun m : Flow b => p m - h m)
      (Eventually.of_forall fun x => (p - h).norm_coe_le_norm _)
    simpa using this
  rw [dist_eq_norm] at hr ⊢
  calc ‖savg l r h - tavg b h‖ = ‖(savg l r h - savg l r p) + (savg l r p - tavg b p) + (tavg b p - tavg b h)‖ := by congr 1; ring
    _ ≤ ‖savg l r h - savg l r p‖ + ‖savg l r p - tavg b p‖ + ‖tavg b p - tavg b h‖ := norm_add₃_le
    _ < ε := by linarith

end Flow
end Dodecagonal
