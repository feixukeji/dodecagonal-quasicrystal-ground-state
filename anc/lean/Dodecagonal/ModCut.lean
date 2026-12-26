import Dodecagonal.ModFam
import Dodecagonal.Bounded

/-! # Cut-offs around the points of the star, and the separation of frequencies -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Rep
open scoped SchwartzMap InnerProductSpace

/-! ### Separation -/

/-- the image of `v` under the conjugation `√3 ↦ -√3` -/
noncomputable def toC' (v : IV) : ℂ := ⟨v.1 - v.2.1 * (√3 / 2) + v.2.2.1 / 2, v.2.1 / 2 - v.2.2.1 * (√3 / 2) + v.2.2.2⟩
lemma toC'_add (u v : IV) : toC' (u + v) = toC' u + toC' v := by
  apply Complex.ext <;> simp only [toC', Prod.fst_add, Prod.snd_add, add_re, add_im] <;> push_cast <;> ring
lemma nsq_toC' (v : IV) : ‖toC' v‖ ^ 2 = formA v - formB v * √3 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [toC', formA, formB]; push_cast
  linear_combination ((v.2.1 : ℝ) ^ 2 / 4 + (v.2.2.1 : ℝ) ^ 2 / 4) * sqrt3_sq
lemma toC'_D (i : Fin 24) : ‖toC' (Dvec i)‖ ≤ 1 := by
  have h : ∀ i, (formA (Dvec i) = 1 ∧ formB (Dvec i) = 0) ∨ (formA (Dvec i) = 2 ∧ formB (Dvec i) = 1) := by decide +kernel
  have h1 : ‖toC' (Dvec i)‖ ^ 2 ≤ 1 := by
    rw [nsq_toC']
    have := sqrt3_gt
    rcases h i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> push_cast <;> linarith
  exact abs_le_of_sq_le_sq' (by rwa [one_pow]) zero_le_one |>.2
lemma toC'_sum {n : ℕ} (d : Fin n → Fin 24) : ‖toC' (∑ j, Dvec (d j))‖ ≤ n := by
  induction n with
  | zero => simp [toC', Complex.ext_iff]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, toC'_add]
    refine (norm_add_le _ _).trans ?_
    push_cast; exact add_le_add (ih _) (toC'_D _)

/-- a nonzero sum of at most `n` elements of `D` has modulus at least `1/n` -/
theorem sep {n : ℕ} (hn : 0 < n) (d : Fin n → Fin 24) (h : ∑ j, Dvec (d j) ≠ 0) : 1 / (n : ℝ) ≤ ‖toC (∑ j, Dvec (d j))‖ := by
  set v := ∑ j, Dvec (d j)
  have h1 := norm_sq_toC v
  have h2 := nsq_toC' v
  have h3 : (‖toC v‖ * ‖toC' v‖) ^ 2 = ((formA v ^ 2 - 3 * formB v ^ 2 : ℤ) : ℝ) := by
    rw [mul_pow, h1, h2]; push_cast; linear_combination -(formB v : ℝ) ^ 2 * sqrt3_sq
  have h4 : 0 < ‖toC v‖ := norm_pos_iff.2 fun h0 => h (toC_eq_zero.1 h0)
  have h5 : 0 < ‖toC' v‖ := by
    refine norm_pos_iff.2 fun h0 => h ?_
    rw [h0, norm_zero, zero_pow two_ne_zero] at h2
    have h6 := int_sqrt3 (m := formA v) (n := -formB v) (by push_cast; linarith)
    have h7 : ‖toC v‖ ^ 2 = 0 := by rw [h1, h6.1, neg_eq_zero.1 h6.2]; simp
    exact absurd h7 (by positivity)
  have h6 : (1 : ℝ) ≤ (‖toC v‖ * ‖toC' v‖) ^ 2 := by
    have h7 : 0 < (‖toC v‖ * ‖toC' v‖) ^ 2 := by positivity
    rw [h3] at h7 ⊢
    exact_mod_cast Int.cast_pos.1 h7
  have h7 : 1 ≤ ‖toC v‖ * ‖toC' v‖ := by
    by_contra hc
    push Not at hc
    have := mul_lt_one_of_nonneg_of_lt_one_left (by positivity) hc hc.le
    rw [sq] at h6; linarith
  have h8 := toC'_sum d
  have h9 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ h9]
  exact h7.trans (mul_le_mul_of_nonneg_left h8 h4.le)

/-- the difference of two sums of at most three elements of `D` -/
lemma sep_diff {m n : ℕ} (hm : 0 < m + n) (h6 : m + n ≤ 6) (d : Fin m → Fin 24) (d' : Fin n → Fin 24) (h : ∑ j, Dvec (d j) ≠ ∑ j, Dvec (d' j)) :
    1 / 6 ≤ ‖toC (∑ j, Dvec (d j)) - toC (∑ j, Dvec (d' j))‖ := by
  have e : ∑ j, Dvec (Fin.append d (fun j => negI (d' j)) j) = ∑ j, Dvec (d j) - ∑ j, Dvec (d' j) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Dvec_negI, Finset.sum_neg_distrib]; ring
  have h1 := sep hm (Fin.append d fun j => negI (d' j)) (by rw [e]; exact sub_ne_zero.2 h)
  rw [e, sub_eq_add_neg, toC_add, toC_neg, ← sub_eq_add_neg] at h1
  refine le_trans ?_ h1
  have h2 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast hm
  exact one_div_le_one_div_of_le h2 (by exact_mod_cast h6)

/-! ### Cut-offs -/

/-- a smooth function equal to `1` on the ball of radius `a` around `c`, and to `0` outside that of radius `b` -/
noncomputable def bpr (c : ℂ) (a b : ℝ) (ha : 0 < a) (hab : a < b) (k : ℂ) : ℝ := (⟨a, b, ha, hab⟩ : ContDiffBump c) k
noncomputable def bcut (c : ℂ) (a b : ℝ) (ha : 0 < a) (hab : a < b) : Cut0 where
  f k := (bpr c a b ha hab k : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp (⟨a, b, ha, hab⟩ : ContDiffBump c).contDiff
  supp := (⟨a, b, ha, hab⟩ : ContDiffBump c).hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero

section
variable {c k : ℂ} {a b : ℝ} {ha : 0 < a} {hab : a < b}
lemma bpr_nonneg : 0 ≤ bpr c a b ha hab k := ContDiffBump.nonneg _
lemma bpr_le : bpr c a b ha hab k ≤ 1 := ContDiffBump.le_one _
lemma bpr_one (h : ‖k - c‖ ≤ a) : bpr c a b ha hab k = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by rw [Metric.mem_closedBall, dist_eq_norm]; exact h)
lemma bpr_zero (h : b ≤ ‖k - c‖) : bpr c a b ha hab k = 0 := ContDiffBump.zero_of_le_dist _ (by rw [dist_eq_norm]; exact h)
lemma bpr_ne (h : bpr c a b ha hab k ≠ 0) : ‖k - c‖ < b := by by_contra h'; exact h (bpr_zero (not_lt.1 h'))
lemma bpr_meas : Measurable (bpr c a b ha hab) := (⟨a, b, ha, hab⟩ : ContDiffBump c).continuous.measurable
lemma bpr_bmr : Bmr (bpr c a b ha hab) := ⟨bpr_meas, 1, fun k => by rw [abs_of_nonneg bpr_nonneg]; exact bpr_le⟩
lemma bpr_neg : bpr (-c) a b ha hab (-k) = bpr c a b ha hab k := by
  rw [bpr, bpr, ContDiffBump.apply, ContDiffBump.apply]
  have e : a⁻¹ • (-k - -c) = -(a⁻¹ • (k - c)) := by rw [← smul_neg]; congr 1; ring
  rw [e]; exact (someContDiffBumpBase ℂ).symmetric _ _
lemma bcut_ne (h : (bcut c a b ha hab).f k ≠ 0) : ‖k - c‖ < b := bpr_ne (ha := ha) (hab := hab) fun h' => h (by rw [bcut]; simp only [h', ofReal_zero])
lemma bcut_one (h : ‖k - c‖ ≤ a) : (bcut c a b ha hab).f k = 1 := by rw [bcut]; simp only [bpr_one h, ofReal_one]
lemma bcut_kr_conj (y : ℂ) : (starRingEnd ℂ) ((bcut c a b ha hab).kr y) = (bcut (-c) a b ha hab).kr y := by
  rw [Cut0.kr_apply', Cut0.kr_apply', Complex.real_smul, Complex.real_smul, map_mul, conj_ofReal, ← integral_conj]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have e : bpr c a b ha hab (-p) = bpr (-c) a b ha hab p := by rw [← bpr_neg (c := c), neg_neg]
  simp only [map_mul, ← Complex.exp_conj, conj_I, map_neg, conj_ofReal, inner_neg_left, ofReal_neg, neg_neg, bcut, e]
  ring_nf
end

/-- the cut-off for products of `n + 1` components with total frequency `v` -/
noncomputable def lev (n : ℕ) (v : ℂ) : Cut0 :=
  bcut v (0.0105 + 0.0115 * n) (0.011 + 0.0115 * n) (by positivity) (by linarith)
/-- the cut-off that defines the component near `Dc j` -/
noncomputable def ctr (j : Fin 24) : ℂ → ℝ := bpr (Dc j) (1 / 100) 0.0105 (by norm_num) (by norm_num)
lemma lev_ne {n : ℕ} {v k : ℂ} (h : (lev n v).f k ≠ 0) : ‖k - v‖ < 0.011 + 0.0115 * n := bcut_ne h
noncomputable def ct (j : Fin 24) : Cut0 := bcut (Dc j) (1 / 100) 0.0105 (by norm_num) (by norm_num)

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] {f g : smAlg Ω}

lemma Rp.mono {m m' : Cut0} (h : Rp m f) (hm : ∀ k, m.f k ≠ 0 → m'.f k = 1) : Rp m' f := by
  obtain ⟨B, hB⟩ := smAlg.bm f
  rw [h.eq hB]; exact cvs_rp m m' hm hB
lemma Rp.mul {m₁ m₂ m₃ : Cut0} (h : Rp m₁ f) (h' : Rp m₂ g) (hm : ∀ p s, m₁.f p ≠ 0 → m₂.f s ≠ 0 → m₃.f (p + s) = 1) : Rp m₃ (f * g) := fun ω => by
  obtain ⟨B, hB⟩ := smAlg.bm f
  obtain ⟨B', hB'⟩ := smAlg.bm g
  have := Cut0.cv_prod m₁ m₂ m₃ hm hB hB' h h' ω
  rw [one_mul] at this; exact this
lemma rp_lev_succ {n : ℕ} {v : ℂ} (h : Rp (lev n v) f) : Rp (lev (n + 1) v) f := h.mono fun k hk => by
  refine bcut_one ((bcut_ne hk).le.trans ?_); push_cast; linarith
lemma rp_lev_mul {n : ℕ} {v w : ℂ} (h : Rp (lev n v) f) (h' : Rp (lev 0 w) g) : Rp (lev (n + 1) (v + w)) (f * g) := h.mul h' fun p s hp hs => by
  refine bcut_one ?_
  have h1 := bcut_ne hp
  have h2 := bcut_ne hs
  have h3 : ‖p + s - (v + w)‖ ≤ ‖p - v‖ + ‖s - w‖ := by rw [show p + s - (v + w) = (p - v) + (s - w) by ring]; exact norm_add_le _ _
  push_cast at h2 ⊢; linarith
lemma rp_lev_one (n : ℕ) : Rp (lev n 0) (1 : smAlg Ω) := fun ω => by
  change ∫ y, (lev n 0).kr y * 1 = 1
  have h1 := (lev n 0).ft_kr 0
  rw [show (lev n 0).f 0 = 1 from bcut_one (by simp; positivity)] at h1
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) h1
  simp

variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
/-- the spectrum -/
lemma con_lev {n : ℕ} {v : ℂ} (h : Rp (lev n v) f) : (R2 P).Con (cl P f) {k | ‖k - v‖ < 0.011 + 0.0115 * n} :=
  h.con.mono fun k hk => lev_ne (by rw [show (lev n v).f k = 1 from hk]; exact one_ne_zero)
end
end Dodecagonal
