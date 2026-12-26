import Dodecagonal.Bernstein

/-! # Products of fields on the unit circle: the differential identity -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ContDiff

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : Rep X)

/-- the space of smooth vectors -/
def Sm : Submodule ℂ X where
  carrier := {b | R.Smooth b}
  add_mem' ha hb := ha.add hb
  zero_mem' := Smooth.zero
  smul_mem' c _ hb := hb.smul c

/-- the space of vectors with `Δ b = -b` -/
def He : Submodule ℂ X where
  carrier := {b | R.Helm 1 b}
  add_mem' ha hb := ha.add hb
  zero_mem' := Helm.zero
  smul_mem' c _ hb := hb.smul c

/-- derivatives as linear maps of smooth vectors -/
noncomputable def Ds (v : ℂ) : R.Sm →ₗ[ℂ] R.Sm where
  toFun b := ⟨R.D v b.1, b.2.D v⟩
  map_add' a b := Subtype.ext (a.2.D_add b.2 v)
  map_smul' c b := Subtype.ext (b.2.D_smul c v)

noncomputable def Dh (v : ℂ) : R.He →ₗ[ℂ] R.He where
  toFun b := ⟨R.D v b.1, b.2.D v⟩
  map_add' a b := Subtype.ext (a.2.smooth.D_add b.2.smooth v)
  map_smul' c b := Subtype.ext (b.2.smooth.D_smul c v)

variable {R}
lemma Ds_comm (v w : ℂ) (b : R.Sm) : R.Ds v (R.Ds w b) = R.Ds w (R.Ds v b) := Subtype.ext (b.2.D_comm v w)
lemma Dh_comm (v w : ℂ) (b : R.He) : R.Dh v (R.Dh w b) = R.Dh w (R.Dh v b) := Subtype.ext (b.2.smooth.D_comm v w)
lemma Dh_helm (b : R.He) : R.Dh 1 (R.Dh 1 b) + R.Dh I (R.Dh I b) = -b := by
  apply Subtype.ext
  have h := b.2.eq
  change R.D 1 (R.D 1 b.1) + R.D I (R.D I b.1) = -b.1
  rw [h]; simp
lemma Ds_decomp (v : ℂ) (b : R.Sm) : R.Ds v b = (v.re : ℂ) • R.Ds 1 b + (v.im : ℂ) • R.Ds I b :=
  Subtype.ext (D_decomp v b.1)
lemma Dh_decomp (v : ℂ) (b : R.He) : R.Dh v b = (v.re : ℂ) • R.Dh 1 b + (v.im : ℂ) • R.Dh I b :=
  Subtype.ext (D_decomp v b.1)

/-- the Laplacian -/
noncomputable def Lap (b : R.Sm) : R.Sm := R.Ds 1 (R.Ds 1 b) + R.Ds I (R.Ds I b)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

lemma hasDerivAt_prod (M : X →L[ℂ] X →L[ℂ] H) {b c : X} (hb : R.Smooth b) (hc : R.Smooth c) (v : ℂ) :
    HasDerivAt (fun t : ℝ => M (R.U (t • v) b) (R.U (t • v) c)) (M (R.D v b) c + M b (R.D v c)) 0 := by
  let B : X →L[ℝ] X →L[ℝ] H := (ContinuousLinearMap.restrictScalarsL ℂ X H ℝ ℝ).comp
    (M.restrictScalars ℝ)
  have h1 := B.hasFDerivAt_of_bilinear (hb.hasDerivAt v 0).hasFDerivAt (hc.hasDerivAt v 0).hasFDerivAt
  exact h1.hasDerivAt.congr_deriv (by simp [B, add_comm, R.zero'])

end Rep

open Rep
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

lemma mul4_smooth {b c : Lp ℂ 4 P} (hb : (R4 P).Smooth b) (hc : (R4 P).Smooth c) : (R2 P).Smooth (mul4 P b c) := by
  let B : Lp ℂ 4 P →L[ℝ] Lp ℂ 4 P →L[ℝ] Lp ℂ 2 P :=
    (ContinuousLinearMap.restrictScalarsL ℂ (Lp ℂ 4 P) (Lp ℂ 2 P) ℝ ℝ).comp ((mul4 P).restrictScalars ℝ)
  have h : ContDiff ℝ ∞ fun y : ℂ => B ((R4 P).U y b) ((R4 P).U y c) :=
    (B.contDiff.comp hb).clm_apply hc
  rw [Rep.Smooth, funext fun y => mul4_equiv y b c]; exact h

lemma D_mul4 {b c : Lp ℂ 4 P} (hb : (R4 P).Smooth b) (hc : (R4 P).Smooth c) (v : ℂ) :
    (R2 P).D v (mul4 P b c) = mul4 P ((R4 P).D v b) c + mul4 P b ((R4 P).D v c) := by
  have h3 : HasDerivAt (fun t : ℝ => (R2 P).U (t • v) (mul4 P b c)) ((R2 P).D v (mul4 P b c)) 0 :=
    hasD_of_smooth (mul4_smooth hb hc) v
  exact h3.unique ((hasDerivAt_prod (mul4 P) hb hc v).congr_of_eventuallyEq
    (Eventually.of_forall fun t => mul4_equiv (t • v) b c))

variable (P) in
/-- products of fields on the circle, as smooth vectors -/
noncomputable def Mh : (R4 P).He →ₗ[ℂ] (R4 P).He →ₗ[ℂ] (R2 P).Sm :=
  LinearMap.mk₂ ℂ (fun b c => ⟨mul4 P b.1 c.1, mul4_smooth b.2.smooth c.2.smooth⟩)
    (fun a b c => Subtype.ext (by simp)) (fun a b c => Subtype.ext (by simp))
    (fun a b c => Subtype.ext (by simp)) (fun a b c => Subtype.ext (by simp))

lemma Mh_coe (b c : (R4 P).He) : (Mh P b c : Lp ℂ 2 P) = mul4 P b.1 c.1 := rfl
lemma Mh_comm (b c : (R4 P).He) : Mh P b c = Mh P c b := Subtype.ext (mul4_comm _ _)

lemma Ds_Mh (v : ℂ) (b c : (R4 P).He) : (R2 P).Ds v (Mh P b c) = Mh P ((R4 P).Dh v b) c + Mh P b ((R4 P).Dh v c) :=
  Subtype.ext (D_mul4 b.2.smooth c.2.smooth v)

/-- complex derivatives -/
noncomputable def dz : (R4 P).He →ₗ[ℂ] (R4 P).He := (R4 P).Dh 1 + I • (R4 P).Dh I
noncomputable def dw : (R4 P).He →ₗ[ℂ] (R4 P).He := (R4 P).Dh 1 - I • (R4 P).Dh I
noncomputable def ez : (R2 P).Sm →ₗ[ℂ] (R2 P).Sm := (R2 P).Ds 1 + I • (R2 P).Ds I
noncomputable def ew : (R2 P).Sm →ₗ[ℂ] (R2 P).Sm := (R2 P).Ds 1 - I • (R2 P).Ds I

lemma dz_dw (b : (R4 P).He) : dz (dw b) = -b := by
  rw [← Dh_helm b]
  simp only [dz, dw, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
  rw [Dh_comm I 1]; match_scalars <;> (ring_nf; try simp only [I_sq]; try ring)

lemma dw_dz (b : (R4 P).He) : dw (dz b) = -b := by
  rw [← Dh_helm b]
  simp only [dz, dw, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [Dh_comm I 1]; match_scalars <;> (ring_nf; try simp only [I_sq]; try ring)

lemma ez_Mh (b c : (R4 P).He) : ez (Mh P b c) = Mh P (dz b) c + Mh P b (dz c) := by
  simp only [ez, dz, LinearMap.add_apply, LinearMap.smul_apply, Ds_Mh, map_add, map_smul]; module

lemma ew_Mh (b c : (R4 P).He) : ew (Mh P b c) = Mh P (dw b) c + Mh P b (dw c) := by
  simp only [ew, dw, LinearMap.sub_apply, LinearMap.smul_apply, Ds_Mh, map_sub, map_smul]; module

lemma Lap_eq (b : (R2 P).Sm) : Rep.Lap b = ez (ew b) := by
  simp only [Rep.Lap, ez, ew, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
  rw [Ds_comm I 1]; match_scalars <;> (ring_nf; try simp only [I_sq]; try ring)

lemma Dh_eq (v : ℂ) (b : (R4 P).He) : (R4 P).Dh v b = (1 / 2 : ℂ) • ((starRingEnd ℂ) v • dz b + v • dw b) := by
  rw [Dh_decomp]
  simp only [dz, dw, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  have h1 : (v.re : ℂ) = (v + (starRingEnd ℂ) v) / 2 := by apply Complex.ext <;> simp
  have h2 : (v.im : ℂ) = ((starRingEnd ℂ) v - v) * I / 2 := by apply Complex.ext <;> simp <;> ring
  rw [h1, h2]
  match_scalars <;> ring

lemma Ds_eq (v : ℂ) (b : (R2 P).Sm) : (R2 P).Ds v b = (1 / 2 : ℂ) • ((starRingEnd ℂ) v • ez b + v • ew b) := by
  rw [Ds_decomp]
  simp only [ez, ew, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  have h1 : (v.re : ℂ) = (v + (starRingEnd ℂ) v) / 2 := by apply Complex.ext <;> simp
  have h2 : (v.im : ℂ) = ((starRingEnd ℂ) v - v) * I / 2 := by apply Complex.ext <;> simp <;> ring
  rw [h1, h2]
  match_scalars <;> ring

lemma Lap_Mh (b c : (R4 P).He) : Rep.Lap (Mh P b c) = (-2 : ℂ) • Mh P b c + Mh P (dz b) (dw c) + Mh P (dw b) (dz c) := by
  rw [Lap_eq, ew_Mh, map_add, ez_Mh, ez_Mh, dz_dw, dz_dw]
  simp only [map_neg, LinearMap.neg_apply]; module

lemma Lap_add (a b : (R2 P).Sm) : Rep.Lap (a + b) = Rep.Lap a + Rep.Lap b := by simp only [Lap_eq, map_add]
lemma Lap_smul (x : ℂ) (b : (R2 P).Sm) : Rep.Lap (x • b) = x • Rep.Lap b := by simp only [Lap_eq, map_smul]

/-- The relation `|s|² (k·y)(l·y) = |y|²|s|⁴/4 - (s·iy)²` for unit vectors `k, l` with `k + l = s`. -/
theorem circle_identity (y : ℂ) (g f : (R4 P).He) :
    Rep.Lap (Mh P ((R4 P).Dh y g) ((R4 P).Dh y f))
      = (((‖y‖ ^ 2 / 4 : ℝ) : ℂ)) • Rep.Lap (Rep.Lap (Mh P g f)) + (R2 P).Ds (I * y) ((R2 P).Ds (I * y) (Mh P g f)) := by
  have hy : ((‖y‖ ^ 2 / 4 : ℝ) : ℂ) = (starRingEnd ℂ) y * y / 4 := by
    rw [Complex.conj_mul']; push_cast; ring
  rw [Dh_eq, Dh_eq, hy]
  simp only [Ds_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Lap_add, Lap_smul, Lap_Mh,
    ez_Mh, ew_Mh, dz_dw, dw_dz, map_neg, LinearMap.neg_apply, map_mul, conj_I]
  match_scalars <;> (ring_nf; try simp only [I_sq]; try ring)

end Dodecagonal
