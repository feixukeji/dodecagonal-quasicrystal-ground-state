import Dodecagonal.Spectral

/-!
# Smooth vectors, Helmholtz vectors, and the two sheets

For smooth vectors `u, b, c` with `Δu = -ρ₁² u`, `Δb = -ρ₂² b`, `Δc = -ρ₃² c` and an equivariant
bilinear map `M`, the correlation `⟪u, M (U_y b) (U_z c)⟫` is a sum of two functions, each of which
is constant along one family of planes: a triangle with sides `ρ₁, ρ₂, ρ₃` has two orientations.
-/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open Filter Topology Complex
open scoped InnerProductSpace ContDiff

namespace Rep
section smooth
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : Rep X)

/-- Smooth vectors. -/
def Smooth (b : X) : Prop := ContDiff ℝ ∞ fun y : ℂ => R.U y b

/-- Derivative of a vector in the direction `v`. -/
noncomputable def D (v : ℂ) (b : X) : X := fderiv ℝ (fun y : ℂ => R.U y b) 0 v

variable {R} {b c : X}

lemma Smooth.differentiable (h : R.Smooth b) : Differentiable ℝ fun y : ℂ => R.U y b :=
  ContDiff.differentiable (n := ∞) h (by simp)

lemma Smooth.hasFDerivAt (h : R.Smooth b) (y : ℂ) :
    HasFDerivAt (fun y : ℂ => R.U y b)
      (((R.U y).toContinuousLinearMap.restrictScalars ℝ).comp (fderiv ℝ (fun y : ℂ => R.U y b) 0)) y := by
  have h0 : HasFDerivAt (fun y : ℂ => R.U y b) (fderiv ℝ (fun y : ℂ => R.U y b) 0) (y - y) := by
    rw [sub_self]; exact (h.differentiable 0).hasFDerivAt
  have h00 : HasFDerivAt (fun z : ℂ => z - y) (ContinuousLinearMap.id ℝ ℂ) y :=
    (hasFDerivAt_id y).sub_const y
  have h1 := HasFDerivAt.comp (g := fun y : ℂ => R.U y b) (f := fun z : ℂ => z - y) y h0 h00
  have h2 := (((R.U y).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
    (x := R.U (y - y) b)).comp y h1
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_fderiv ?_
  · show R.U z b = R.U y (R.U (z - y) b)
    rw [← R.add', add_sub_cancel]
  · ext v; rfl

lemma Smooth.fderiv_apply (h : R.Smooth b) (y v : ℂ) :
    fderiv ℝ (fun y : ℂ => R.U y b) y v = R.U y (R.D v b) := by
  rw [(h.hasFDerivAt y).fderiv]; rfl

lemma Smooth.D (h : R.Smooth b) (v : ℂ) : R.Smooth (R.D v b) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ fun y : ℂ => R.U y b) := ContDiff.fderiv_right h (by simp)
  have h2 : ContDiff ℝ ∞ fun y => fderiv ℝ (fun y : ℂ => R.U y b) y v := h1.clm_apply contDiff_const
  rw [Smooth, funext fun y => (h.fderiv_apply y v).symm]; exact h2

lemma Smooth.U (h : R.Smooth b) (x : ℂ) : R.Smooth (R.U x b) := by
  have h1 : ContDiff ℝ ∞ fun y : ℂ => R.U (y + x) b :=
    ContDiff.comp (g := fun y : ℂ => R.U y b) h (contDiff_id.add contDiff_const)
  rw [Smooth, funext fun y => (R.add' y x b).symm]; exact h1

lemma Smooth.add (h : R.Smooth b) (h' : R.Smooth c) : R.Smooth (b + c) := by
  have h1 : ContDiff ℝ ∞ fun y : ℂ => R.U y b + R.U y c := ContDiff.add h h'
  rw [Smooth, funext fun y => map_add (R.U y) b c]; exact h1

lemma Smooth.smul (h : R.Smooth b) (a : ℂ) : R.Smooth (a • b) := by
  have h1 : ContDiff ℝ ∞ fun y : ℂ => a • R.U y b := ContDiff.const_smul a h
  rw [Smooth, funext fun y => map_smul (R.U y) a b]; exact h1

lemma D_add_left (v w : ℂ) (b : X) : R.D (v + w) b = R.D v b + R.D w b := map_add _ _ _
lemma D_smul_left (r : ℝ) (v : ℂ) (b : X) : R.D (r • v) b = r • R.D v b := map_smul _ _ _

lemma Smooth.D_add (h : R.Smooth b) (h' : R.Smooth c) (v : ℂ) :
    R.D v (b + c) = R.D v b + R.D v c := by
  have := ((h.differentiable 0).hasFDerivAt.add (h'.differentiable 0).hasFDerivAt).fderiv
  rw [Rep.D, Rep.D, Rep.D, ← _root_.add_apply, ← this]
  congr 2; funext y; simp

lemma Smooth.D_smul (h : R.Smooth b) (a : ℂ) (v : ℂ) : R.D v (a • b) = a • R.D v b := by
  have := ((h.differentiable 0).hasFDerivAt.const_smul a).fderiv
  rw [Rep.D, Rep.D, ← _root_.smul_apply, ← this]
  congr 2; funext y; simp

lemma Smooth.D_U (h : R.Smooth b) (v x : ℂ) : R.D v (R.U x b) = R.U x (R.D v b) := by
  rw [← h.fderiv_apply, Rep.D]
  have h1 := (h.hasFDerivAt (0 + x)).comp (0:ℂ) ((hasFDerivAt_id (0:ℂ)).add_const x)
  have h2 : HasFDerivAt (fun y : ℂ => R.U y (R.U x b)) _ 0 :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun y => (R.add' y x b).symm)
  rw [h2.fderiv, (h.hasFDerivAt x).fderiv]
  simp

lemma Smooth.D_comm (h : R.Smooth b) (v w : ℂ) : R.D v (R.D w b) = R.D w (R.D v b) := by
  have h2 : ContDiffAt ℝ ∞ (fun y : ℂ => R.U y b) 0 := ContDiff.contDiffAt h
  have hs : IsSymmSndFDerivAt ℝ (fun y : ℂ => R.U y b) 0 := h2.isSymmSndFDerivAt (by simp)
  have h1 : ContDiff ℝ ∞ (fderiv ℝ fun y : ℂ => R.U y b) := ContDiff.fderiv_right h (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ fun y : ℂ => R.U y b) 0 := h1.differentiable (by simp) 0
  have key : ∀ v w, R.D v (R.D w b) = fderiv ℝ (fderiv ℝ fun y : ℂ => R.U y b) 0 v w := by
    intro v w
    have e : (fun y : ℂ => R.U y (R.D w b)) = fun y => fderiv ℝ (fun y : ℂ => R.U y b) y w :=
      funext fun y => (h.fderiv_apply y w).symm
    rw [Rep.D, e, fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [key, key]; exact hs v w

/-- derivative along a line -/
lemma Smooth.hasDerivAt (h : R.Smooth b) (v : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => R.U (t • v) b) (R.U (t • v) (R.D v b)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t • v) ((1:ℝ) • v) t := (hasDerivAt_id t).smul_const v
  have h2 := (h.hasFDerivAt (t • v)).comp_hasDerivAt t h1
  rw [one_smul] at h2
  exact h2

variable (R) in
/-- Helmholtz vectors: smooth vectors with `Δ b = -ρ² b`. -/
structure Helm (ρ : ℝ) (b : X) : Prop where
  smooth : R.Smooth b
  eq : R.D 1 (R.D 1 b) + R.D I (R.D I b) = (-(ρ:ℂ) ^ 2) • b

lemma Helm.D {ρ : ℝ} (h : R.Helm ρ b) (v : ℂ) : R.Helm ρ (R.D v b) := by
  refine ⟨h.smooth.D v, ?_⟩
  have e := congrArg (R.D v) h.eq
  rw [((h.smooth.D 1).D 1).D_add ((h.smooth.D I).D I), h.smooth.D_smul, (h.smooth.D 1).D_comm v 1,
    h.smooth.D_comm v 1, (h.smooth.D I).D_comm v I, h.smooth.D_comm v I] at e
  exact e

lemma Helm.U {ρ : ℝ} (h : R.Helm ρ b) (x : ℂ) : R.Helm ρ (R.U x b) := by
  refine ⟨h.smooth.U x, ?_⟩
  rw [h.smooth.D_U, (h.smooth.D 1).D_U, h.smooth.D_U, (h.smooth.D I).D_U, ← map_add, h.eq, map_smul]

end smooth

section sheets
variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {R : Rep X} {S : Rep H} {M : X →L[ℂ] X →L[ℂ] H}

/-- bilinear product rule along lines -/
lemma hasDerivAt_corr {b c : X} (hb : R.Smooth b) (hc : R.Smooth c) (u : H) (v w : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ⟪u, M (R.U (t • v) b) (R.U (t • w) c)⟫_ℂ)
      (⟪u, M (R.U (t • v) (R.D v b)) (R.U (t • w) c)⟫_ℂ
        + ⟪u, M (R.U (t • v) b) (R.U (t • w) (R.D w c))⟫_ℂ) t := by
  let L : H →L[ℝ] ℂ := (innerSL ℂ u).restrictScalars ℝ
  let B : X →L[ℝ] X →L[ℝ] H := (ContinuousLinearMap.restrictScalarsL ℂ X H ℝ ℝ).comp
    (M.restrictScalars ℝ)
  have h1 := B.hasFDerivAt_of_bilinear (hb.hasDerivAt v t).hasFDerivAt (hc.hasDerivAt w t).hasFDerivAt
  have h2 := (L.hasFDerivAt.comp t h1).hasDerivAt
  exact h2.congr_deriv (by simp [L, B, inner_add_right, add_comm])

variable (hM : ∀ x b c, S.U x (M b c) = M (R.U x b) (R.U x c))
include hM

/-- invariance, infinitesimally -/
lemma product_rule {u : H} {b c : X} (hu : S.Smooth u) (hb : R.Smooth b) (hc : R.Smooth c) (v : ℂ) :
    ⟪S.D v u, M b c⟫_ℂ = -(⟪u, M (R.D v b) c⟫_ℂ + ⟪u, M b (R.D v c)⟫_ℂ) := by
  have h1 := hasDerivAt_corr (M := M) hb hc u v v 0
  simp only [zero_smul, R.zero'] at h1
  have e : (fun t : ℝ => ⟪u, M (R.U (t • v) b) (R.U (t • v) c)⟫_ℂ)
      = fun t : ℝ => ⟪S.U ((-t) • v) u, M b c⟫_ℂ := by
    funext t
    rw [← hM, ← (S.U ((-t) • v)).inner_map_map u, ← S.add']
    congr 1
    rw [← add_smul, neg_add_cancel, zero_smul, S.zero']
  rw [e] at h1
  have h2 : HasDerivAt (fun t : ℝ => S.U ((-t) • v) u) (-(S.D v u)) 0 := by
    have h3 := hu.hasDerivAt v (-(0:ℝ))
    have h4 := HasDerivAt.scomp (0:ℝ) h3 (hasDerivAt_neg (0:ℝ))
    simpa [Function.comp_def, S.zero'] using h4
  have h5 := h2.inner ℂ (hasDerivAt_const (0:ℝ) (M b c))
  have h6 := h1.unique h5
  rw [h6]; simp

variable {ρ₁ ρ₂ ρ₃ : ℝ} {u : H} (hu : S.Helm ρ₁ u)
include hu

/-- the relation `∑ᵢ T(∂ᵢ b, ∂ᵢ c) = κ₀ T(b, c)` -/
lemma dot_rel {b c : X} (hb : R.Helm ρ₂ b) (hc : R.Helm ρ₃ c) :
    ⟪u, M (R.D 1 b) (R.D 1 c)⟫_ℂ + ⟪u, M (R.D I b) (R.D I c)⟫_ℂ
      = ((ρ₂:ℂ) ^ 2 + (ρ₃:ℂ) ^ 2 - (ρ₁:ℂ) ^ 2) / 2 * ⟪u, M b c⟫_ℂ := by
  have key : ∀ v, ⟪S.D v (S.D v u), M b c⟫_ℂ = ⟪u, M (R.D v (R.D v b)) c⟫_ℂ
      + 2 * ⟪u, M (R.D v b) (R.D v c)⟫_ℂ + ⟪u, M b (R.D v (R.D v c))⟫_ℂ := by
    intro v
    rw [product_rule hM (hu.smooth.D v) hb.smooth hc.smooth,
      product_rule hM hu.smooth (hb.smooth.D v) hc.smooth,
      product_rule hM hu.smooth hb.smooth (hc.smooth.D v)]
    ring
  have h1 := congrArg₂ (· + ·) (key 1) (key I)
  rw [← inner_add_left, hu.eq, inner_smul_left] at h1
  have h2 : ⟪u, M (R.D 1 (R.D 1 b)) c⟫_ℂ + ⟪u, M (R.D I (R.D I b)) c⟫_ℂ
      = -(ρ₂:ℂ) ^ 2 * ⟪u, M b c⟫_ℂ := by
    rw [← inner_add_right, ← _root_.add_apply, ← map_add, hb.eq, map_smul,
      _root_.smul_apply, inner_smul_right]
  have h3 : ⟪u, M b (R.D 1 (R.D 1 c))⟫_ℂ + ⟪u, M b (R.D I (R.D I c))⟫_ℂ
      = -(ρ₃:ℂ) ^ 2 * ⟪u, M b c⟫_ℂ := by
    rw [← inner_add_right, ← map_add, hc.eq, map_smul, inner_smul_right]
  simp only [map_neg, map_pow, conj_ofReal] at h1
  linear_combination (-1/2) * h1 + (-1/2) * h2 + (-1/2) * h3

/-- The antisymmetric form `T(∂₁ b, ∂₂ c) - T(∂₂ b, ∂₁ c)`. -/
noncomputable def _root_.Dodecagonal.Rep.ant (R : Rep X) (M : X →L[ℂ] X →L[ℂ] H) (u : H) (b c : X) : ℂ :=
  ⟪u, M (R.D 1 b) (R.D I c)⟫_ℂ - ⟪u, M (R.D I b) (R.D 1 c)⟫_ℂ

/-- The part of the correlation on one sheet. -/
noncomputable def _root_.Dodecagonal.Rep.sheet (R : Rep X) (M : X →L[ℂ] X →L[ℂ] H) (u : H) (σ : ℝ)
    (b c : X) : ℂ := ⟪u, M b c⟫_ℂ + σ * R.ant M u b c

omit hM hu in
lemma lap_left {b : X} (hb : R.Helm ρ₂ b) (c : X) :
    ⟪u, M (R.D 1 (R.D 1 b)) c⟫_ℂ + ⟪u, M (R.D I (R.D I b)) c⟫_ℂ = -(ρ₂:ℂ) ^ 2 * ⟪u, M b c⟫_ℂ := by
  rw [← inner_add_right, ← _root_.add_apply, ← map_add, hb.eq, map_smul,
    _root_.smul_apply, inner_smul_right]

omit hM hu in
lemma lap_right {c : X} (hc : R.Helm ρ₃ c) (b : X) :
    ⟪u, M b (R.D 1 (R.D 1 c))⟫_ℂ + ⟪u, M b (R.D I (R.D I c))⟫_ℂ = -(ρ₃:ℂ) ^ 2 * ⟪u, M b c⟫_ℂ := by
  rw [← inner_add_right, ← map_add, hc.eq, map_smul, inner_smul_right]

/-- first order equations on a sheet, first direction -/
lemma sheet_one {b c : X} (hb : R.Helm ρ₂ b) (hc : R.Helm ρ₃ c) {κ₀ σ : ℝ}
    (hκ : κ₀ = (ρ₂ ^ 2 + ρ₃ ^ 2 - ρ₁ ^ 2) / 2) (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) :
    -(ρ₂:ℂ) ^ 2 * R.sheet M u σ b (R.D 1 c) = κ₀ * R.sheet M u σ (R.D 1 b) c
      - σ * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) * R.sheet M u σ (R.D I b) c := by
  have hκ' : (κ₀:ℂ) = ((ρ₂:ℂ) ^ 2 + (ρ₃:ℂ) ^ 2 - (ρ₁:ℂ) ^ 2) / 2 := by rw [hκ]; push_cast; ring
  have hσ' : (σ:ℂ) ^ 2 * ((ρ₂:ℂ) ^ 2 * (ρ₃:ℂ) ^ 2 - (κ₀:ℂ) ^ 2) = 1 := by exact_mod_cast hσ
  have d1 := dot_rel hM hu (hb.D 1) hc
  have d2 := dot_rel hM hu (hb.D I) hc
  have d3 := dot_rel hM hu hb (hc.D I)
  have l1 := lap_left (M := M) (u := u) hb (R.D 1 c)
  have l2 := lap_left (M := M) (u := u) hb (R.D I c)
  have r1 := lap_right (M := M) (u := u) hc (R.D I b)
  rw [← hκ'] at d1 d2 d3
  simp only [Rep.sheet, Rep.ant]
  rw [hb.smooth.D_comm I 1] at *
  rw [hc.smooth.D_comm I 1] at *
  generalize ⟪u, M (R.D 1 (R.D 1 b)) (R.D 1 c)⟫_ℂ = x1 at *
  generalize ⟪u, M (R.D 1 (R.D I b)) (R.D I c)⟫_ℂ = x2 at *
  generalize ⟪u, M (R.D 1 (R.D I b)) (R.D 1 c)⟫_ℂ = x3 at *
  generalize ⟪u, M (R.D I (R.D I b)) (R.D I c)⟫_ℂ = x4 at *
  generalize ⟪u, M (R.D I (R.D I b)) (R.D 1 c)⟫_ℂ = x5 at *
  generalize ⟪u, M (R.D 1 (R.D 1 b)) (R.D I c)⟫_ℂ = x6 at *
  generalize ⟪u, M (R.D 1 b) (R.D 1 (R.D I c))⟫_ℂ = x7 at *
  generalize ⟪u, M (R.D I b) (R.D I (R.D I c))⟫_ℂ = x8 at *
  generalize ⟪u, M (R.D I b) (R.D 1 (R.D 1 c))⟫_ℂ = x9 at *
  generalize ⟪u, M (R.D 1 b) c⟫_ℂ = y1 at *
  generalize ⟪u, M (R.D I b) c⟫_ℂ = y2 at *
  generalize ⟪u, M b (R.D 1 c)⟫_ℂ = y3 at *
  generalize ⟪u, M b (R.D I c)⟫_ℂ = y4 at *
  linear_combination (exp := 1) d1 - l1 + σ * κ₀ * d2 - σ * κ₀ * l2 - σ * (ρ₂:ℂ) ^ 2 * d3
    + σ * (ρ₂:ℂ) ^ 2 * r1 + (x2 - x5) * hσ'

/-- first order equations on a sheet, second direction -/
lemma sheet_two {b c : X} (hb : R.Helm ρ₂ b) (hc : R.Helm ρ₃ c) {κ₀ σ : ℝ}
    (hκ : κ₀ = (ρ₂ ^ 2 + ρ₃ ^ 2 - ρ₁ ^ 2) / 2) (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) :
    -(ρ₂:ℂ) ^ 2 * R.sheet M u σ b (R.D I c) = κ₀ * R.sheet M u σ (R.D I b) c
      + σ * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) * R.sheet M u σ (R.D 1 b) c := by
  have hκ' : (κ₀:ℂ) = ((ρ₂:ℂ) ^ 2 + (ρ₃:ℂ) ^ 2 - (ρ₁:ℂ) ^ 2) / 2 := by rw [hκ]; push_cast; ring
  have hσ' : (σ:ℂ) ^ 2 * ((ρ₂:ℂ) ^ 2 * (ρ₃:ℂ) ^ 2 - (κ₀:ℂ) ^ 2) = 1 := by exact_mod_cast hσ
  have d1 := dot_rel hM hu (hb.D 1) hc
  have d2 := dot_rel hM hu (hb.D I) hc
  have d4 := dot_rel hM hu hb (hc.D 1)
  have l1 := lap_left (M := M) (u := u) hb (R.D 1 c)
  have l2 := lap_left (M := M) (u := u) hb (R.D I c)
  have r2 := lap_right (M := M) (u := u) hc (R.D 1 b)
  rw [← hκ'] at d1 d2 d4
  simp only [Rep.sheet, Rep.ant]
  rw [hb.smooth.D_comm I 1] at *
  rw [hc.smooth.D_comm I 1] at *
  generalize ⟪u, M (R.D 1 (R.D 1 b)) (R.D 1 c)⟫_ℂ = x1 at *
  generalize ⟪u, M (R.D 1 (R.D I b)) (R.D I c)⟫_ℂ = x2 at *
  generalize ⟪u, M (R.D 1 (R.D I b)) (R.D 1 c)⟫_ℂ = x3 at *
  generalize ⟪u, M (R.D I (R.D I b)) (R.D I c)⟫_ℂ = x4 at *
  generalize ⟪u, M (R.D I (R.D I b)) (R.D 1 c)⟫_ℂ = x5 at *
  generalize ⟪u, M (R.D 1 (R.D 1 b)) (R.D I c)⟫_ℂ = x6 at *
  generalize ⟪u, M (R.D 1 b) (R.D I (R.D I c))⟫_ℂ = z1 at *
  generalize ⟪u, M (R.D I b) (R.D 1 (R.D I c))⟫_ℂ = z2 at *
  generalize ⟪u, M (R.D 1 b) (R.D 1 (R.D 1 c))⟫_ℂ = z3 at *
  generalize ⟪u, M (R.D 1 b) c⟫_ℂ = y1 at *
  generalize ⟪u, M (R.D I b) c⟫_ℂ = y2 at *
  generalize ⟪u, M b (R.D 1 c)⟫_ℂ = y3 at *
  generalize ⟪u, M b (R.D I c)⟫_ℂ = y4 at *
  linear_combination (exp := 1) d2 - l2 - σ * (ρ₂:ℂ) ^ 2 * (r2 - d4) + σ * κ₀ * (l1 - d1)
    - (x6 - x3) * hσ'

omit hM hu in
lemma D_decomp (v : ℂ) (b : X) : R.D v b = (v.re : ℂ) • R.D 1 b + (v.im : ℂ) • R.D I b := by
  have : v = v.re • (1:ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [this, D_add_left, D_smul_left, D_smul_left]
  simp

omit hM hu in
lemma sheet_smul_add_left {b b' c : X} (hb : R.Smooth b) (hb' : R.Smooth b') (x y : ℂ) (σ : ℝ) :
    R.sheet M u σ (x • b + y • b') c = x * R.sheet M u σ b c + y * R.sheet M u σ b' c := by
  simp only [Rep.sheet, Rep.ant]
  rw [(hb.smul x).D_add (hb'.smul y), (hb.smul x).D_add (hb'.smul y), hb.D_smul, hb.D_smul,
    hb'.D_smul, hb'.D_smul]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, inner_add_right, inner_smul_right]
  ring

omit hM hu in
lemma sheet_smul_add_right {b c c' : X} (hc : R.Smooth c) (hc' : R.Smooth c') (x y : ℂ) (σ : ℝ) :
    R.sheet M u σ b (x • c + y • c') = x * R.sheet M u σ b c + y * R.sheet M u σ b c' := by
  simp only [Rep.sheet, Rep.ant]
  rw [(hc.smul x).D_add (hc'.smul y), (hc.smul x).D_add (hc'.smul y), hc.D_smul, hc.D_smul,
    hc'.D_smul, hc'.D_smul]
  simp only [map_add, map_smul, inner_add_right, inner_smul_right]
  ring

/-- The rotation-dilation taking the second to the third side. -/
noncomputable def _root_.Dodecagonal.slope (ρ₂ ρ₃ κ₀ σ : ℝ) : ℂ :=
  (-(κ₀:ℂ) + I * (σ * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) : ℝ)) / (ρ₂:ℂ) ^ 2

/-- On a sheet, a derivative of `c` is a derivative of `b` in a rotated direction. -/
lemma sheet_dir {b c : X} (hb : R.Helm ρ₂ b) (hc : R.Helm ρ₃ c) {κ₀ σ : ℝ} (h2 : ρ₂ ≠ 0)
    (hκ : κ₀ = (ρ₂ ^ 2 + ρ₃ ^ 2 - ρ₁ ^ 2) / 2) (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) (v : ℂ) :
    R.sheet M u σ b (R.D v c) = R.sheet M u σ (R.D (slope ρ₂ ρ₃ κ₀ σ * v) b) c := by
  have h1 := sheet_one hM hu hb hc hκ hσ
  have h3 := sheet_two hM hu hb hc hκ hσ
  have h2' : (ρ₂:ℂ) ^ 2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 h2
  rw [D_decomp v c, D_decomp (slope ρ₂ ρ₃ κ₀ σ * v) b,
    sheet_smul_add_left (hb.smooth.D 1) (hb.smooth.D I),
    sheet_smul_add_right (hc.smooth.D 1) (hc.smooth.D I)]
  set τ : ℝ := σ * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) with hτ
  have hτ' : (σ:ℂ) * ((ρ₂:ℂ) ^ 2 * (ρ₃:ℂ) ^ 2 - (κ₀:ℂ) ^ 2) = (τ:ℂ) := by rw [hτ]; push_cast; ring
  rw [hτ'] at h1 h3
  have es : slope ρ₂ ρ₃ κ₀ σ = ((-κ₀ / ρ₂ ^ 2 : ℝ) : ℂ) + ((τ / ρ₂ ^ 2 : ℝ) : ℂ) * I := by
    rw [slope, ← hτ]; push_cast; field_simp
  have hre : ∀ x y : ℝ, ((x:ℂ) + y * I).re = x := fun x y => by simp
  have him : ∀ x y : ℝ, ((x:ℂ) + y * I).im = y := fun x y => by simp
  have e1 : ((slope ρ₂ ρ₃ κ₀ σ * v).re : ℂ) = (-κ₀ * v.re - τ * v.im) / (ρ₂:ℂ) ^ 2 := by
    have : (slope ρ₂ ρ₃ κ₀ σ * v).re = (-κ₀ * v.re - τ * v.im) / ρ₂ ^ 2 := by
      rw [es, Complex.mul_re, hre, him]; ring
    rw [this]; push_cast; ring
  have e2 : ((slope ρ₂ ρ₃ κ₀ σ * v).im : ℂ) = (-κ₀ * v.im + τ * v.re) / (ρ₂:ℂ) ^ 2 := by
    have : (slope ρ₂ ρ₃ κ₀ σ * v).im = (-κ₀ * v.im + τ * v.re) / ρ₂ ^ 2 := by
      rw [es, Complex.mul_im, hre, him]; ring
    rw [this]; push_cast; ring
  rw [e1, e2]
  generalize R.sheet M u σ b (R.D 1 c) = A1 at *
  generalize R.sheet M u σ b (R.D I c) = A2 at *
  generalize R.sheet M u σ (R.D 1 b) c = B1 at *
  generalize R.sheet M u σ (R.D I b) c = B2 at *
  field_simp
  linear_combination (-(v.re:ℂ)) * h1 - (v.im:ℂ) * h3

omit hM hu in
lemma hasDerivAt_sheet {b c : X} (hb : R.Smooth b) (hc : R.Smooth c) (v w : ℂ) (σ t : ℝ) :
    HasDerivAt (fun t : ℝ => R.sheet M u σ (R.U (t • v) b) (R.U (t • w) c))
      (R.sheet M u σ (R.D v (R.U (t • v) b)) (R.U (t • w) c)
        + R.sheet M u σ (R.U (t • v) b) (R.D w (R.U (t • w) c))) t := by
  have h0 := hasDerivAt_corr (M := M) hb hc u v w t
  have h1 := hasDerivAt_corr (M := M) (hb.D 1) (hc.D I) u v w t
  have h2 := hasDerivAt_corr (M := M) (hb.D I) (hc.D 1) u v w t
  have h3 := h0.add ((h1.sub h2).const_mul (σ:ℂ))
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [Rep.sheet, Rep.ant, hb.D_U, hc.D_U]; rfl
  · simp only [Rep.sheet, Rep.ant, hb.D_U, hc.D_U, (hb.D v).D_U, (hc.D w).D_U, hb.D_comm 1 v,
      hb.D_comm I v, hc.D_comm 1 w, hc.D_comm I w]
    ring

/-- The part on a sheet is invariant under a two-parameter group. -/
theorem sheet_invariant {b c : X} (hb : R.Helm ρ₂ b) (hc : R.Helm ρ₃ c) {κ₀ σ : ℝ} (h2 : ρ₂ ≠ 0)
    (hκ : κ₀ = (ρ₂ ^ 2 + ρ₃ ^ 2 - ρ₁ ^ 2) / 2) (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) (z : ℂ) :
    R.sheet M u σ (R.U (-(slope ρ₂ ρ₃ κ₀ σ * z)) b) (R.U z c) = R.sheet M u σ b c := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ =>
      R.sheet M u σ (R.U (t • (-(slope ρ₂ ρ₃ κ₀ σ * z))) b) (R.U (t • z) c)) 0 t := by
    intro t
    refine (hasDerivAt_sheet hb.smooth hc.smooth _ _ σ t).congr_deriv ?_
    rw [sheet_dir hM hu (hb.U _) (hc.U _) h2 hκ hσ]
    have e : ∀ v b, R.D (-v) b = (-1:ℂ) • R.D v b := fun v b => by
      rw [Rep.D, map_neg, neg_one_smul]; rfl
    rw [e]
    have := sheet_smul_add_left (M := M) (u := u) (σ := σ)
      (c := R.U (t • z) c) ((hb.U (t • -(slope ρ₂ ρ₃ κ₀ σ * z))).smooth.D (slope ρ₂ ρ₃ κ₀ σ * z))
      ((hb.U (t • -(slope ρ₂ ρ₃ κ₀ σ * z))).smooth.D (slope ρ₂ ρ₃ κ₀ σ * z)) (-1) 0
    simp only [zero_smul, add_zero, zero_mul] at this
    rw [this]; ring
  have h3 := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) 1 0
  simpa [R.zero'] using h3

/-- The correlation along the plane adapted to one sheet. -/
theorem two_sheets {b c : X} (hb : R.Helm ρ₂ b) (hc : R.Helm ρ₃ c) {κ₀ σ : ℝ} (h2 : ρ₂ ≠ 0)
    (hκ : κ₀ = (ρ₂ ^ 2 + ρ₃ ^ 2 - ρ₁ ^ 2) / 2) (hσ : σ ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1) (z : ℂ) :
    ⟪u, M (R.U (-(slope ρ₂ ρ₃ κ₀ σ * z)) b) (R.U z c)⟫_ℂ = 1 / 2 * R.sheet M u σ b c
      + 1 / 2 * R.sheet M u (-σ) (R.U ((slope ρ₂ ρ₃ κ₀ (-σ) - slope ρ₂ ρ₃ κ₀ σ) * z) b) c := by
  have e : ∀ b c, ⟪u, M b c⟫_ℂ = 1 / 2 * R.sheet M u σ b c + 1 / 2 * R.sheet M u (-σ) b c := by
    intro b c; simp only [Rep.sheet]; push_cast; ring
  have hσ' : (-σ) ^ 2 * (ρ₂ ^ 2 * ρ₃ ^ 2 - κ₀ ^ 2) = 1 := by rw [neg_sq]; exact hσ
  rw [e, sheet_invariant hM hu hb hc h2 hκ hσ]
  congr 2
  have := sheet_invariant hM hu (hb.U ((slope ρ₂ ρ₃ κ₀ (-σ) - slope ρ₂ ρ₃ κ₀ σ) * z)) hc h2 hκ hσ' z
  rw [← R.add'] at this
  rw [← this]
  congr 3; ring

end sheets
end Rep
end Dodecagonal
