import Dodecagonal.E1

/-! # Theorem 1.2 (c), upper bound: the trial field -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex Flow
open scoped ENNReal NNReal InnerProductSpace

namespace Trig
variable {d ι κ : Type*} [Fintype d] [Fintype ι] [Fintype κ] [DecidableEq d] (T : Trig d ι) (S : Trig d κ) (b : d → ℂ)

lemma hci (c : ℂ) (n : d → ℤ) : Integrable (fun l : Flow b => c * ch n l) (haar b) := (ch_integrable b _).const_mul _

theorem mix1 : ((∫ l, T.f b l * S.f b l ∂(haar b) : ℝ) : ℂ) = ∑ o, S.c o * ∑ i, if T.n i + S.n o = 0 then T.c i else 0 := by
  rw [← integral_complex_ofReal]
  have e : ∀ l : Flow b, ((T.f b l * S.f b l : ℝ) : ℂ) = ∑ o, ∑ i, (S.c o * T.c i) * ch (T.n i + S.n o) l := by
    intro l
    push_cast
    rw [← fC_eq, ← fC_eq, fC, fC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ch_add]; ring
  simp only [e]
  rw [integral_finsetSum _ fun o _ => integrable_finsetSum _ fun i _ => hci b _ _]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [integral_finsetSum _ fun i _ => hci b _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_ch, mul_ite, mul_ite, mul_one, mul_zero, mul_zero]

theorem mix2 : ((∫ l, T.f b l ^ 2 * S.f b l ∂(haar b) : ℝ) : ℂ)
    = ∑ o, S.c o * ∑ i, ∑ j, if T.n i + T.n j + S.n o = 0 then T.c i * T.c j else 0 := by
  rw [← integral_complex_ofReal]
  have e : ∀ l : Flow b, ((T.f b l ^ 2 * S.f b l : ℝ) : ℂ) = ∑ o, ∑ i, ∑ j, (S.c o * (T.c i * T.c j)) * ch (T.n i + T.n j + S.n o) l := by
    intro l
    push_cast
    rw [← fC_eq, ← fC_eq, fC, fC, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ch_add, ch_add]; ring
  simp only [e]
  rw [integral_finsetSum _ fun o _ => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hci b _ _]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hci b _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hci b _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_ch, mul_ite, mul_ite, mul_one, mul_zero, mul_zero]

theorem mix3 : ((∫ l, T.f b l ^ 3 * S.f b l ∂(haar b) : ℝ) : ℂ)
    = ∑ o, S.c o * ∑ i, ∑ j, ∑ k, if T.n i + T.n j + T.n k + S.n o = 0 then T.c i * T.c j * T.c k else 0 := by
  rw [← integral_complex_ofReal]
  have e : ∀ l : Flow b, ((T.f b l ^ 3 * S.f b l : ℝ) : ℂ)
      = ∑ o, ∑ i, ∑ j, ∑ k, (S.c o * (T.c i * T.c j * T.c k)) * ch (T.n i + T.n j + T.n k + S.n o) l := by
    intro l
    push_cast
    rw [← fC_eq, ← fC_eq, fC, fC, pow_succ, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ch_add, ch_add, ch_add]; ring
  simp only [e]
  rw [integral_finsetSum _ fun o _ => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hci b _ _]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hci b _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hci b _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hci b _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_ch, mul_ite, mul_ite, mul_one, mul_zero, mul_zero]

/-- the elastic energy of a trigonometric polynomial -/
theorem elast_trig : elast (haar b) (T.f b) = ENNReal.ofReal (∑ i, ‖T.c i‖ ^ 2 * Wsym (kv b (T.n i))) := by
  rw [elast, (T.isSpectral b).spm_eq, specM, lintegral_finsetSum_measure,
    ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Wsym_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (sq_nonneg _)]

end Trig

/-- the amplitude of the correction -/
noncomputable def wco (t : ℝ) (o : Option (Fin 50 × Fin 12)) : ℝ := -(gco t (ofr o) / (2 * Wsym (toC (ofr o))))

lemma Wsym_neg (k : ℂ) : Wsym (-k) = Wsym k := by rw [Wsym, Wsym, norm_neg]

lemma wco_neg (t : ℝ) (o) : wco t (oneg o) = wco t o := by
  rw [wco, wco, ofr_neg, gco, gco, A2_neg, A3_neg, toC_neg, Wsym_neg]

/-- the first-order correction `w` -/
noncomputable def corT (t : ℝ) : Trig (Fin 4) (Option (Fin 50 × Fin 12)) where
  n o := vecZ (ofr o)
  c o := wco t o
  neg := oneg
  inj := vecZ_injective.comp ofr_inj
  n_neg o := by rw [ofr_neg, vecZ_neg]
  c_neg o := by rw [conj_ofReal, wco_neg]

/-- the trial field `tΨ + a w` -/
noncomputable def triT (t a : ℝ) : Trig (Fin 4) (Fin 24 ⊕ Option (Fin 50 × Fin 12)) where
  n := Sum.elim (fun i => vecZ (Dvec i)) fun o => vecZ (ofr o)
  c := Sum.elim (fun _ => (t : ℂ)) fun o => ((a * wco t o : ℝ) : ℂ)
  neg := Sum.map negI oneg
  inj := by
    refine Function.Injective.sumElim (vecZ_injective.comp Dvec_injective) (vecZ_injective.comp ofr_inj) fun i o h => ?_
    exact ofr_ne_D o i (vecZ_injective h).symm
  n_neg := by
    rintro (i | o)
    · change vecZ (Dvec (negI i)) = -vecZ (Dvec i); rw [Dvec_negI, vecZ_neg]
    · change vecZ (ofr (oneg o)) = -vecZ (ofr o); rw [ofr_neg, vecZ_neg]
  c_neg := by
    rintro (i | o)
    · change (t : ℂ) = (starRingEnd ℂ) t; rw [conj_ofReal]
    · change ((a * wco t (oneg o) : ℝ) : ℂ) = (starRingEnd ℂ) ((a * wco t o : ℝ) : ℂ); rw [conj_ofReal, wco_neg]

/-- the trial field -/
noncomputable def triF (t a : ℝ) : Flow (gens 1) → ℝ := (triT t a).f (gens 1)

lemma triF_eq (t a : ℝ) (l : Flow (gens 1)) : triF t a l = qcField t 1 l + a * (corT t).f (gens 1) l := by
  have h : (triT t a).fC (gens 1) l = (qcT t).fC (gens 1) l + a * (corT t).fC (gens 1) l := by
    rw [Trig.fC, Trig.fC, Trig.fC, Fintype.sum_sum_type, Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun o _ => ?_)
    change ((a * wco t o : ℝ) : ℂ) * ch (vecZ (ofr o)) l = a * ((wco t o : ℂ) * ch (vecZ (ofr o)) l)
    push_cast; ring
  rw [Trig.fC_eq, Trig.fC_eq, Trig.fC_eq] at h
  exact_mod_cast h

lemma triF_memLp (t a : ℝ) {p : ℝ≥0∞} : MemLp (triF t a) p (haar (gens 1)) := (triT t a).f_memLp _

theorem triF_elast (t a : ℝ) : elast (haar (gens 1)) (triF t a) = ENNReal.ofReal (a ^ 2 * e1 t) := by
  rw [triF, Trig.elast_trig, Fintype.sum_sum_type]
  refine congrArg ENNReal.ofReal ?_
  have h1 : ∑ i : Fin 24, ‖(triT t a).c (Sum.inl i)‖ ^ 2 * Wsym (kv (gens 1) ((triT t a).n (Sum.inl i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    change _ * Wsym (kv (gens 1) (vecZ (Dvec i))) = 0
    rw [kv_vecZ, one_mul, (Wsym_eq_zero (toC (Dvec i))).2 (Dc_mem_K i), mul_zero]
  rw [h1, zero_add, ← e1_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  change ‖((a * wco t o : ℝ) : ℂ)‖ ^ 2 * Wsym (kv (gens 1) (vecZ (ofr o))) = _
  rw [kv_vecZ, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, wco]
  have := (Wsym_ofr_pos o).ne'
  field_simp; ring

/-! ### Expansion of the potential energy -/
section gen
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {u w : X → ℝ}

lemma cint {g : X → ℝ} (hg : Continuous g) : Integrable g P := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

lemma split3 (hu : Continuous u) (hw : Continuous w) {r : ℝ} : ∫ l, (2 * r * u l - 3 * u l ^ 2 + 4 * u l ^ 3) * w l ∂P
    = 2 * r * (∫ l, u l * w l ∂P) - 3 * (∫ l, u l ^ 2 * w l ∂P) + 4 * ∫ l, u l ^ 3 * w l ∂P := by
  have i1 : Integrable (fun l => 2 * r * (u l * w l)) P := cint (by fun_prop)
  have i2 : Integrable (fun l => 3 * (u l ^ 2 * w l)) P := cint (by fun_prop)
  have i3 : Integrable (fun l => 4 * (u l ^ 3 * w l)) P := cint (by fun_prop)
  have s1 : ∫ l, (2 * r * (u l * w l) - 3 * (u l ^ 2 * w l) + 4 * (u l ^ 3 * w l)) ∂P
      = ∫ l, (2 * r * (u l * w l) - 3 * (u l ^ 2 * w l)) ∂P + ∫ l, 4 * (u l ^ 3 * w l) ∂P := integral_add (i1.sub i2) i3
  have s2 : ∫ l, (2 * r * (u l * w l) - 3 * (u l ^ 2 * w l)) ∂P = ∫ l, 2 * r * (u l * w l) ∂P - ∫ l, 3 * (u l ^ 2 * w l) ∂P := integral_sub i1 i2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← s2, ← s1]
  exact integral_congr_ae (Eventually.of_forall fun l => by simp only; ring)

lemma pot_taylor {r u h B : ℝ} (hr : r ≤ 1) (hu : |u| ≤ 1) (hh : |h| ≤ B) :
    r * (u + h) ^ 2 - (u + h) ^ 3 + (u + h) ^ 4 ≤ (r * u ^ 2 - u ^ 3 + u ^ 4) + (2 * r * u - 3 * u ^ 2 + 4 * u ^ 3) * h + h ^ 2 * (10 + 5 * B + B ^ 2) := by
  have e : r * (u + h) ^ 2 - (u + h) ^ 3 + (u + h) ^ 4 = (r * u ^ 2 - u ^ 3 + u ^ 4) + (2 * r * u - 3 * u ^ 2 + 4 * u ^ 3) * h
      + h ^ 2 * (r - 3 * u - h + 6 * u ^ 2 + 4 * u * h + h ^ 2) := by ring
  rw [e]
  have hB : 0 ≤ B := (abs_nonneg h).trans hh
  rw [abs_le] at hu
  have h1 : h ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hh).1]) (abs_le.1 hh).2
  have h2 : u * h ≤ B := by
    calc u * h ≤ |u * h| := le_abs_self _
      _ = |u| * |h| := abs_mul _ _
      _ ≤ 1 * B := mul_le_mul (abs_le.2 hu) hh (abs_nonneg _) (by norm_num)
      _ = B := one_mul B
  have h3 := (abs_le.1 hh).1
  have h4 : r - 3 * u - h + 6 * u ^ 2 + 4 * u * h + h ^ 2 ≤ 10 + 5 * B + B ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left h4 (sq_nonneg h)
  linarith

lemma energy_trial (hu : Continuous u) (hw : Continuous w) {r a B : ℝ} (hr : r ≤ 1) (hu1 : ∀ l, |u l| ≤ 1) (hw1 : ∀ l, |w l| ≤ B)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ∫ l, (r * (u l + a * w l) ^ 2 - (u l + a * w l) ^ 3 + (u l + a * w l) ^ 4) ∂P
      ≤ ∫ l, (r * u l ^ 2 - u l ^ 3 + u l ^ 4) ∂P + a * (∫ l, (2 * r * u l - 3 * u l ^ 2 + 4 * u l ^ 3) * w l ∂P) + a ^ 2 * (B ^ 2 * (10 + 5 * B + B ^ 2)) := by
  have i1 : Integrable (fun l => r * u l ^ 2 - u l ^ 3 + u l ^ 4) P := cint (by fun_prop)
  have i2 : Integrable (fun l => a * ((2 * r * u l - 3 * u l ^ 2 + 4 * u l ^ 3) * w l)) P := cint (by fun_prop)
  have i3 : Integrable (fun _ : X => a ^ 2 * (B ^ 2 * (10 + 5 * B + B ^ 2))) P := integrable_const _
  have i12 : Integrable (fun l => (r * u l ^ 2 - u l ^ 3 + u l ^ 4) + a * ((2 * r * u l - 3 * u l ^ 2 + 4 * u l ^ 3) * w l)) P := i1.add i2
  have s1 := integral_add i12 i3
  have s2 := integral_add i1 i2
  have s3 : ∫ _, a ^ 2 * (B ^ 2 * (10 + 5 * B + B ^ 2)) ∂P = a ^ 2 * (B ^ 2 * (10 + 5 * B + B ^ 2)) := by simp
  rw [← integral_const_mul, ← s2]
  refine le_trans ?_ (le_of_eq (s1.trans (congrArg₂ (· + ·) rfl s3)))
  refine integral_mono (cint (by fun_prop)) (i12.add i3) fun l => ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hw1 l)
  have h3 : |a * w l| ≤ B := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact (mul_le_mul ha1 (hw1 l) (abs_nonneg _) (by norm_num)).trans (one_mul _).le
  have h4 := pot_taylor hr (hu1 l) h3
  have h6 : w l ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw1 l) 2
  have h7 : 0 ≤ 10 + 5 * B + B ^ 2 := by positivity
  have h5 : (a * w l) ^ 2 * (10 + 5 * B + B ^ 2) ≤ a ^ 2 * (B ^ 2 * (10 + 5 * B + B ^ 2)) := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 h7) (sq_nonneg a)
  simp only
  linarith

end gen

/-! ### The first-order term -/

lemma cross1 (t : ℝ) : ∫ l, qcField t 1 l * (corT t).f (gens 1) l ∂(haar (gens 1)) = 0 := by
  have h := (qcT t).mix1 (corT t) (gens 1)
  have h2 : ∑ o, (corT t).c o * ∑ i, (if (qcT t).n i + (corT t).n o = 0 then (qcT t).c i else 0) = 0 := by
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    refine if_neg ?_
    change vecZ (Dvec i) + vecZ (ofr o) ≠ 0
    rw [← vecZ_add, Ne, vecZ_eq_zero]
    intro h3
    apply ofr_ne_D o (negI i)
    rw [Dvec_negI]; exact eq_neg_of_add_eq_zero_right h3
  rw [h2] at h
  exact_mod_cast h

lemma cross2 (t : ℝ) : ∫ l, qcField t 1 l ^ 2 * (corT t).f (gens 1) l ∂(haar (gens 1)) = ∑ o, wco t o * (t ^ 2 * A2 (ofr o)) := by
  have h := (qcT t).mix2 (corT t) (gens 1)
  have h2 : ∀ o, ∑ i, ∑ j, (if (qcT t).n i + (qcT t).n j + (corT t).n o = 0 then (qcT t).c i * (qcT t).c j else 0) = ((t ^ 2 * A2 (ofr o) : ℝ) : ℂ) := by
    intro o
    rw [← A2_neg, A2]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if vecZ (Dvec i) + vecZ (Dvec j) + vecZ (ofr o) = 0 then (t : ℂ) * t else 0) = _
    have hiff : vecZ (Dvec i) + vecZ (Dvec j) + vecZ (ofr o) = 0 ↔ Dvec i + Dvec j = -ofr o := by
      rw [← vecZ_add, ← vecZ_add, vecZ_eq_zero, add_eq_zero_iff_eq_neg]
    by_cases h5 : Dvec i + Dvec j = -ofr o
    · rw [if_pos (hiff.2 h5), if_pos h5]; push_cast; ring
    · rw [if_neg (fun h6 => h5 (hiff.1 h6)), if_neg h5]; simp
  simp only [h2] at h
  have h3 : ∀ o, (corT t).c o = ((wco t o : ℝ) : ℂ) := fun o => rfl
  simp only [h3] at h
  exact_mod_cast h

lemma cross3 (t : ℝ) : ∫ l, qcField t 1 l ^ 3 * (corT t).f (gens 1) l ∂(haar (gens 1)) = ∑ o, wco t o * (t ^ 3 * A3 (ofr o)) := by
  have h := (qcT t).mix3 (corT t) (gens 1)
  have h2 : ∀ o, ∑ i, ∑ j, ∑ k, (if (qcT t).n i + (qcT t).n j + (qcT t).n k + (corT t).n o = 0 then (qcT t).c i * (qcT t).c j * (qcT t).c k else 0)
      = ((t ^ 3 * A3 (ofr o) : ℝ) : ℂ) := by
    intro o
    rw [← A3_neg, A3]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (if vecZ (Dvec i) + vecZ (Dvec j) + vecZ (Dvec k) + vecZ (ofr o) = 0 then (t : ℂ) * t * t else 0) = _
    have hiff : vecZ (Dvec i) + vecZ (Dvec j) + vecZ (Dvec k) + vecZ (ofr o) = 0 ↔ Dvec i + Dvec j + Dvec k = -ofr o := by
      rw [← vecZ_add, ← vecZ_add, ← vecZ_add, vecZ_eq_zero, add_eq_zero_iff_eq_neg]
    by_cases h5 : Dvec i + Dvec j + Dvec k = -ofr o
    · rw [if_pos (hiff.2 h5), if_pos h5]; push_cast; ring
    · rw [if_neg (fun h6 => h5 (hiff.1 h6)), if_neg h5]; simp
  simp only [h2] at h
  have h3 : ∀ o, (corT t).c o = ((wco t o : ℝ) : ℂ) := fun o => rfl
  simp only [h3] at h
  exact_mod_cast h

lemma first_alg' {ι : Type*} [Fintype ι] (r t : ℝ) (A B W : ι → ℝ) (hW : ∀ o, 0 < W o) :
    2 * r * 0 - 3 * (∑ o, -((-3 * t ^ 2 * A o + 4 * t ^ 3 * B o) / (2 * W o)) * (t ^ 2 * A o))
      + 4 * (∑ o, -((-3 * t ^ 2 * A o + 4 * t ^ 3 * B o) / (2 * W o)) * (t ^ 3 * B o))
      = -2 * ∑ o, (-3 * t ^ 2 * A o + 4 * t ^ 3 * B o) ^ 2 / (4 * W o) := by
  rw [mul_zero, zero_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  have := (hW o).ne'
  field_simp; ring

lemma first_alg (r t : ℝ) : 2 * r * 0 - 3 * (∑ o, wco t o * (t ^ 2 * A2 (ofr o))) + 4 * (∑ o, wco t o * (t ^ 3 * A3 (ofr o))) = -2 * e1 t := by
  rw [← e1_eq]
  exact first_alg' r t (fun o => (A2 (ofr o) : ℝ)) (fun o => (A3 (ofr o) : ℝ)) (fun o => Wsym (toC (ofr o))) Wsym_ofr_pos

/-- `𝔼[f'(u) w] = -2 e₁` -/
lemma first_order (r t : ℝ) : ∫ l, (2 * r * qcField t 1 l - 3 * qcField t 1 l ^ 2 + 4 * qcField t 1 l ^ 3) * (corT t).f (gens 1) l ∂(haar (gens 1)) = -2 * e1 t := by
  have hu : Continuous (qcField t 1) := (qcT t).f_continuous (gens 1)
  have hw : Continuous ((corT t).f (gens 1)) := (corT t).f_continuous (gens 1)
  have c1 := cross1 t
  have c2 := cross2 t
  have c3 := cross3 t
  have h0 := first_alg r t
  revert c1 c2 c3 hu hw
  generalize qcField t 1 = u
  generalize (corT t).f (gens 1) = w
  intro hu hw c1 c2 c3
  have h := split3 (P := haar (gens 1)) hu hw (r := r)
  rw [c1, c2, c3] at h
  exact h.trans h0

/-- a bound for the correction, uniform in `t` -/
noncomputable def Bw : ℝ := ∑ o, (3 * (A2 (ofr o) : ℝ) + 4 * A3 (ofr o)) / (2 * Wsym (toC (ofr o)))

lemma Bw_nonneg : 0 ≤ Bw := Finset.sum_nonneg fun o _ => by have := Wsym_ofr_pos o; positivity

lemma cor_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (l : Flow (gens 1)) : |(corT t).f (gens 1) l| ≤ Bw := by
  have h := (corT t).f_bound (gens 1) l
  rw [Real.norm_eq_abs] at h
  refine h.trans (Finset.sum_le_sum fun o _ => ?_)
  change ‖((wco t o : ℝ) : ℂ)‖ ≤ _
  have hW := Wsym_ofr_pos o
  rw [Complex.norm_real, Real.norm_eq_abs, wco, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * Wsym (toC (ofr o)))]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h2 : t ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have h3 : t ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have h4 : (0 : ℝ) ≤ A2 (ofr o) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ A3 (ofr o) := Nat.cast_nonneg _
  have h6 : 0 ≤ t ^ 2 := by positivity
  have h7 : 0 ≤ t ^ 3 := by positivity
  rw [gco, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h2 h4, mul_le_mul_of_nonneg_right h3 h5, mul_nonneg h6 h4, mul_nonneg h7 h5]

lemma qc_le {t : ℝ} (h0 : 0 ≤ t) (l : Flow (gens 1)) : |qcField t 1 l| ≤ 24 * t := by
  have h := (qcT t).f_bound (gens 1) l
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  change ∑ _i : Fin 24, ‖(t : ℂ)‖ = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Complex.norm_real, Real.norm_of_nonneg h0, nsmul_eq_mul]; norm_num

/-- the trial field is bounded -/
lemma triF_le {t a : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : 0 ≤ a) (l : Flow (gens 1)) : |triF t a l| ≤ 24 * t + a * Bw := by
  rw [triF_eq]
  refine (abs_add_le _ _).trans (add_le_add (qc_le h0 l) ?_)
  rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left (cor_le h0 h1 l) ha

/-- the error constant -/
noncomputable def Kup : ℝ := Bw ^ 2 * (10 + 5 * Bw + Bw ^ 2)
lemma Kup_nonneg : 0 ≤ Kup := by have := Bw_nonneg; unfold Kup; positivity

/-- **Theorem 1.2 (c), upper bound** for the trial field, `K` uniform in `t ∈ [0, 1/24]`. -/
theorem triF_energy {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 24) {C : ℝ} (hC : 1 ≤ C) :
    energyC (haar (gens 1)) (rOf t) C (triF t (1 / C)) ≤ ((eOf t - e1 t / C + Kup / C ^ 2 : ℝ) : EReal) := by
  have hCp : 0 < C := by linarith
  have he1 : 0 ≤ e1 t := by
    rw [← e1_eq]; exact Finset.sum_nonneg fun o _ => div_nonneg (sq_nonneg _) (by have := Wsym_ofr_pos o; positivity)
  have ha0 : 0 ≤ 1 / C := by positivity
  have ha1 : 1 / C ≤ 1 := by rw [div_le_one hCp]; exact hC
  have hr1 : rOf t ≤ 1 := by unfold rOf; nlinarith
  have hE : energyF (haar (gens 1)) (rOf t) (triF t (1 / C)) ≤ eOf t - 2 * e1 t / C + Kup / C ^ 2 := by
    have h := energy_trial (P := haar (gens 1)) (u := qcField t 1) (w := (corT t).f (gens 1)) ((qcT t).f_continuous (gens 1))
      ((corT t).f_continuous (gens 1)) (B := Bw) hr1 (fun l => (qc_le h0 l).trans (by linarith)) (fun l => cor_le h0 (by linarith) l) ha0 ha1
    have s3 : ∫ l, (rOf t * qcField t 1 l ^ 2 - qcField t 1 l ^ 3 + qcField t 1 l ^ 4) ∂(haar (gens 1)) = eOf t := qc_energy t 1
    rw [s3, first_order] at h
    have e : energyF (haar (gens 1)) (rOf t) (triF t (1 / C)) = ∫ l, (rOf t * (qcField t 1 l + 1 / C * (corT t).f (gens 1) l) ^ 2
        - (qcField t 1 l + 1 / C * (corT t).f (gens 1) l) ^ 3 + (qcField t 1 l + 1 / C * (corT t).f (gens 1) l) ^ 4) ∂(haar (gens 1)) := by
      unfold energyF
      exact integral_congr_ae (Eventually.of_forall fun l => by simp only; rw [triF_eq])
    rw [e]
    refine h.trans (le_of_eq ?_)
    rw [Kup]; field_simp; ring
  refine energyC_le_iff.2 ⟨?_, ?_⟩
  · rw [triF_elast, ← ENNReal.ofReal_mul hCp.le]; exact ENNReal.ofReal_ne_top
  · rw [triF_elast, ← ENNReal.ofReal_mul hCp.le, ENNReal.toReal_ofReal (by positivity)]
    have : C * ((1 / C) ^ 2 * e1 t) = e1 t / C := by field_simp
    rw [this]
    have e : 2 * e1 t / C = e1 t / C + e1 t / C := by ring
    linarith

/-- **Theorem 1.2 (c), upper bound**: `min E_{r,C} ≤ e(r) - e₁(t(r))/C + K/C²` with `K` independent of `r` and `C ≥ 1`. -/
theorem theorem_1_2_c_upper : ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 24 → ∀ C : ℝ, 1 ≤ C →
    Emin (rOf t) C ≤ ((eOf t - e1 t / C + K / C ^ 2 : ℝ) : EReal) := by
  refine ⟨Kup, fun t h0 h1 C hC => ?_⟩
  exact (Emin_le (triF_memLp t (1 / C)) (rOf t) (by linarith)).trans (triF_energy h0 h1 hC)

/-- `e₁` is positive -/
theorem e1_pos {t : ℝ} (h : 0 < t) : 0 < e1 t := by
  have h1 := sqrt3_gt
  have h2 := sqrt3_lt
  have c4 : (530 : ℝ) < 51702 - 29544 * √3 := by linarith
  have c5 : (-19548 : ℝ) < -1905792 + 1089024 * √3 := by linarith
  have c6 : (216747 : ℝ) < 15647731879781709281 / 740459312450 - 4470780537080488366 / 370229656225 * √3 := by linarith
  have e : e1 t = t ^ 4 * ((51702 - 29544 * √3) + (-1905792 + 1089024 * √3) * t
      + (15647731879781709281 / 740459312450 - 4470780537080488366 / 370229656225 * √3) * t ^ 2) := by rw [e1]; ring
  rw [e]
  refine mul_pos (by positivity) ?_
  have h3 := mul_lt_mul_of_pos_right c5 h
  have h4 := mul_lt_mul_of_pos_right c6 (by positivity : 0 < t ^ 2)
  nlinarith [sq_nonneg (t - 451 / 10000)]

end Dodecagonal
