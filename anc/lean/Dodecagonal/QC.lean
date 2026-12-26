import Dodecagonal.Trig

/-! # Dodecagonal quasicrystals as stationary fields -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex Flow
open scoped ENNReal InnerProductSpace

/-- The function `Ψ_{θ,λ}(x) = Σ_{d ∈ D} cos(w d · x + λ(d))`, `w = e^{iθ}`; `λ` is a homomorphism from
`ℤ[ζ] ≅ ℤ⁴` to `ℝ/2πℤ`. -/
noncomputable def Psi (w : ℂ) (l : IV →+ Real.Angle) (x : ℂ) : ℝ :=
  ∑ i : Fin 24, (((⟪w * Dc i, x⟫_ℝ : ℝ) : Real.Angle) + l (Dvec i)).cos

/-- the four generators of the rotated lattice `w ℤ[ζ]` -/
noncomputable def gens (w : ℂ) : Fin 4 → ℂ := fun j => w * ζ ^ (j : ℕ)

/-- integer vectors as functions -/
def vecZ (v : IV) : Fin 4 → ℤ := ![v.1, v.2.1, v.2.2.1, v.2.2.2]

lemma vecZ_injective : Function.Injective vecZ := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [vecZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

lemma vecZ_add (u v : IV) : vecZ (u + v) = vecZ u + vecZ v := by
  funext j; fin_cases j <;> simp [vecZ]
lemma vecZ_neg (u : IV) : vecZ (-u) = -vecZ u := by
  funext j; fin_cases j <;> simp [vecZ]
lemma vecZ_zero : vecZ 0 = 0 := by
  funext j; fin_cases j <;> simp [vecZ]
lemma vecZ_eq_zero {u : IV} : vecZ u = 0 ↔ u = 0 := by
  rw [← vecZ_zero]; exact vecZ_injective.eq_iff
lemma vecZ_surj (n : Fin 4 → ℤ) : ∃ v, vecZ v = n := by
  refine ⟨(n 0, n 1, n 2, n 3), ?_⟩
  funext j; fin_cases j <;> simp [vecZ]

lemma kv_vecZ (w : ℂ) (v : IV) : kv (gens w) (vecZ v) = w * toC v := by
  simp only [kv, gens, Fin.sum_univ_four, vecZ, toC]
  simp; ring

lemma gens_indep {w : ℂ} (hw : w ≠ 0) (n : Fin 4 → ℤ) (h : kv (gens w) n = 0) : n = 0 := by
  obtain ⟨v, rfl⟩ := vecZ_surj n
  rw [kv_vecZ] at h
  rw [vecZ_eq_zero]; exact toC_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hw)

/-- the trigonometric polynomial `tΨ` over the 4-torus -/
noncomputable def qcT (t : ℝ) : Trig (Fin 4) (Fin 24) where
  n i := vecZ (Dvec i)
  c _ := t
  neg := negI
  inj := vecZ_injective.comp Dvec_injective
  n_neg i := by rw [Dvec_negI, vecZ_neg]
  c_neg _ := by rw [conj_ofReal]

/-- The stationary field `tΨ_{θ,λ}` with uniformly distributed `λ`; the probability space is the torus of
phases. -/
noncomputable def qcField (t : ℝ) (w : ℂ) : Flow (gens w) → ℝ := (qcT t).f (gens w)

lemma qc_ergodic {w : ℂ} (hw : ‖w‖ = 1) : ErgodicVAdd ℂ (Flow (gens w)) (haar (gens w)) :=
  Flow.ergodic (gens_indep (norm_ne_zero_iff.1 (by rw [hw]; norm_num)))

lemma w_mul_Dc_mem {w : ℂ} (hw : ‖w‖ = 1) (i : Fin 24) : w * Dc i ∈ Kset :=
  ((mem_starPts hw).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))).1

lemma qc_sharp (t : ℝ) {w : ℂ} (hw : ‖w‖ = 1) : SharpField (haar (gens w)) (qcField t w) := by
  refine (qcT t).sharp _ fun i _ => ?_
  change kv (gens w) (vecZ (Dvec i)) ∈ Kset
  rw [kv_vecZ]; exact w_mul_Dc_mem hw i

lemma qc_memLp (t : ℝ) (w : ℂ) {p : ℝ≥0∞} : MemLp (qcField t w) p (haar (gens w)) := (qcT t).f_memLp _

lemma qc_mean2 (t : ℝ) (w : ℂ) : ∫ l, qcField t w l ^ 2 ∂(haar (gens w)) = 24 * t ^ 2 := by
  rw [qcField, Trig.mean2]
  simp [qcT]

lemma qc_mean3 (t : ℝ) (w : ℂ) : ∫ l, qcField t w l ^ 3 ∂(haar (gens w)) = 192 * t ^ 3 := by
  have h := (qcT t).mean3 (gens w)
  have e : ∑ i, ∑ j, ∑ k, (if (qcT t).n i + (qcT t).n j + (qcT t).n k = 0 then
      (qcT t).c i * (qcT t).c j * (qcT t).c k else 0) = OneStar.m3 fun i => (t : ℂ) * (fun _ => 1) i := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    refine if_congr ?_ (by simp [qcT]) rfl
    change vecZ (Dvec i) + vecZ (Dvec j) + vecZ (Dvec k) = 0 ↔ _
    rw [← vecZ_add, ← vecZ_add, vecZ_eq_zero]
  rw [e, m3_smul, OneStar.m3_one] at h
  have h' : ∫ l, qcField t w l ^ 3 ∂(haar (gens w)) = t ^ 3 * 192 := by exact_mod_cast h
  rw [h']; ring

lemma qc_mean4 (t : ℝ) (w : ℂ) : ∫ l, qcField t w l ^ 4 ∂(haar (gens w)) = 3384 * t ^ 4 := by
  have h := (qcT t).mean4 (gens w)
  have e : ∑ i, ∑ j, ∑ k, ∑ m, (if (qcT t).n i + (qcT t).n j + (qcT t).n k + (qcT t).n m = 0 then
      (qcT t).c i * (qcT t).c j * (qcT t).c k * (qcT t).c m else 0) = OneStar.m4 fun i => (t : ℂ) * (fun _ => 1) i := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun m _ => ?_
    refine if_congr ?_ (by simp [qcT]) rfl
    change vecZ (Dvec i) + vecZ (Dvec j) + vecZ (Dvec k) + vecZ (Dvec m) = 0 ↔ _
    rw [← vecZ_add, ← vecZ_add, ← vecZ_add, vecZ_eq_zero]
  rw [e, m4_smul, OneStar.m4_one] at h
  have h' : ∫ l, qcField t w l ^ 4 ∂(haar (gens w)) = t ^ 4 * 3384 := by exact_mod_cast h
  rw [h']; ring

/-- The energy of the quasicrystal of amplitude `t` at `r = 12 t - 282 t²` is `e(r)`. -/
theorem qc_energy (t : ℝ) (w : ℂ) : energyF (haar (gens w)) (rOf t) (qcField t w) = eOf t := by
  rw [energyF_eq (qc_memLp t w), qc_mean2, qc_mean3, qc_mean4, rOf, eOf]; ring

/-! ### Phases -/

/-- the isomorphism `ℝ/ℤ ≅ ℝ/2πℤ` -/
noncomputable def ang : UnitAddCircle ≃+ Real.Angle :=
  AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity)

/-- The homomorphism `ℤ[ζ] → ℝ/2πℤ` belonging to a point of the torus. -/
noncomputable def homOf {b : Fin 4 → ℂ} (l : Flow b) : IV →+ Real.Angle where
  toFun v := ∑ j, vecZ v j • ang (l j)
  map_zero' := by
    rw [vecZ_zero]; exact Finset.sum_eq_zero fun j _ => zero_smul ℤ _
  map_add' u v := by
    rw [vecZ_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => add_smul (vecZ u j) (vecZ v j) (ang (l j))

lemma toCircle_ang (x : UnitAddCircle) : Real.Angle.toCircle (ang x) = AddCircle.toCircle x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    have e : ang (x : UnitAddCircle) = ((x * (1⁻¹ * (2 * Real.pi)) : ℝ) : Real.Angle) :=
      AddCircle.equivAddCircle_apply_mk _ _ _ _ x
    refine (congrArg _ e).trans ?_
    rw [Real.Angle.toCircle_coe]
    refine Eq.trans ?_ (AddCircle.toCircle_apply_mk x).symm
    congr 1; ring

lemma toCircle_zsmul' (m : ℤ) (x : Real.Angle) : Real.Angle.toCircle (m • x) = Real.Angle.toCircle x ^ m := by
  induction m using Int.induction_on with
  | zero => rw [zero_smul, zpow_zero, Real.Angle.toCircle_zero]
  | succ n ih => rw [add_smul, one_smul, Real.Angle.toCircle_add, ih, zpow_add, zpow_one]
  | pred n ih => rw [sub_smul, one_smul, sub_eq_add_neg, Real.Angle.toCircle_add, ih, zpow_sub, zpow_one,
      Real.Angle.toCircle_neg]

lemma toCircle_sum_zsmul (n : Fin 4 → ℤ) (θ : Fin 4 → Real.Angle) :
    Real.Angle.toCircle (∑ j, n j • θ j) = ∏ j, Real.Angle.toCircle (θ j) ^ n j := by
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Real.Angle.toCircle_add, toCircle_zsmul']

lemma toCircle_homOf {b : Fin 4 → ℂ} (l : Flow b) (v : IV) :
    ((homOf l v).toCircle : ℂ) = ch (vecZ v) l := by
  change ((Real.Angle.toCircle (∑ j : Fin 4, vecZ v j • ang (l j)) : Circle) : ℂ) = _
  rw [toCircle_sum_zsmul, ch_prod]
  simp only [toCircle_ang, Fin.prod_univ_four, Circle.coe_mul, Circle.coe_zpow]

/-- the basis of `ℤ⁴` -/
def bas : Fin 4 → IV := ![(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)]

lemma bas_decomp (v : IV) : v = ∑ j, vecZ v j • bas j := by
  obtain ⟨p, q, r, s⟩ := v
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [Fin.sum_univ_four, vecZ, bas]

/-- Every homomorphism is given by a point of the torus. -/
lemma homOf_surj (b : Fin 4 → ℂ) (h : IV →+ Real.Angle) : ∃ l : Flow b, homOf l = h := by
  refine ⟨fun j => ang.symm (h (bas j)), ?_⟩
  refine AddMonoidHom.ext fun v => ?_
  change ∑ j, vecZ v j • ang (ang.symm (h (bas j))) = h v
  simp only [AddEquiv.apply_symm_apply]
  conv_rhs => rw [bas_decomp v, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_zsmul h _ _).symm

/-- The sample functions of the field `qcField t w` are the functions `tΨ_{θ,λ}`. -/
theorem qcField_vadd (t : ℝ) (w : ℂ) (l : Flow (gens w)) (x : ℂ) :
    qcField t w (x +ᵥ l) = t * Psi w (homOf l) x := by
  have h1 : (qcField t w (x +ᵥ l) : ℂ) = _ := (qcT t).f_vadd (gens w) x l
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.re_sum] at h2
  rw [h2, Psi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((t : ℂ) * (cexp ((⟪kv (gens w) (vecZ (Dvec i)), x⟫_ℝ : ℂ) * I) * ch (vecZ (Dvec i)) l)).re = _
  rw [Complex.re_ofReal_mul, kv_vecZ, ← toCircle_homOf]
  congr 1
  have h3 : cexp ((⟪w * toC (Dvec i), x⟫_ℝ : ℂ) * I) = (Real.Angle.toCircle (⟪w * Dc i, x⟫_ℝ : ℝ) : ℂ) := by
    rw [Real.Angle.toCircle_coe, Circle.coe_exp]; rfl
  rw [h3, ← Circle.coe_mul, ← Real.Angle.toCircle_add]
  generalize ((⟪w * Dc i, x⟫_ℝ : ℝ) : Real.Angle) + homOf l (Dvec i) = θ
  induction θ using Real.Angle.induction_on with
  | _ y => rw [Real.Angle.toCircle_coe, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.Angle.cos_coe]

end Dodecagonal
