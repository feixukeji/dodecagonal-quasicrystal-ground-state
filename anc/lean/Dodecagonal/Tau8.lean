import Dodecagonal.Tau7
import Dodecagonal.Between

/-! # The verified weights satisfy the certificate principle -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex Between

/-- measurable functions which are bounded on `[0, 16]` -/
def BM (h : ℝ → ℝ) : Prop := Measurable h ∧ ∃ C : ℝ, ∀ t, 0 ≤ t → t ≤ 16 → |h t| ≤ C
lemma BM.add {h h' : ℝ → ℝ} (a : BM h) (b : BM h') : BM fun t => h t + h' t := by
  obtain ⟨m, C, hC⟩ := a
  obtain ⟨m', C', hC'⟩ := b
  exact ⟨m.add m', C + C', fun t h0 h1 => (abs_add_le _ _).trans (add_le_add (hC t h0 h1) (hC' t h0 h1))⟩
lemma BM.of_cont {h : ℝ → ℝ} (a : Continuous h) : BM h := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 16) a.continuousOn
  exact ⟨a.measurable, C, fun t h0 h1 => hC t ⟨h0, h1⟩⟩
lemma BM.corr (T : Fin 43 → ℝ) : BM (Between.corr T) := by
  have hm : Measurable (Between.corr T) := by
    unfold Between.corr
    exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const
  refine ⟨hm, ∑ i, |T i|, fun t _ _ => ?_⟩
  unfold Between.corr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

lemma vv_neg (k l m n : ℂ) : vv (-k) (-l) (-m) (-n) = vv k l m n := by
  have h1 : -k + -l = -(k + l) := by ring
  have h2 : Opp (-k) (-l) (-m) (-n) = Opp k l m n := by
    apply propext; unfold Opp; simp only [neg_inj]
  simp only [vv, h1, norm_neg, neg_eq_zero, sS_neg, sL_neg, sM_neg, h2]

/-- positivity for a finite family of pairs -/
lemma vv_psd {ι : Type*} [Fintype ι] {s : ℂ} (hs : s ≠ 0) (p : ι → ℂ × ℂ) (hp : ∀ i, (p i).1 + (p i).2 = s) :
    (Matrix.of fun i j => vv (p i).1 (p i).2 (-(p j).1) (-(p j).2)).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [← vv_pairs (k₁ := (p i).1) (k₂ := (p i).2) (k₃ := -(p j).1) (k₄ := -(p j).2) (by linear_combination hp i - hp j), ← vv_neg]
    simp only [neg_neg]
  set T : Finset (ℂ × ℂ) := Finset.univ.image p ∪ Finset.univ.image fun i => (p i).swap with hT
  set z : ℂ × ℂ → ℂ := fun q => ∑ i, (((if p i = q then x i else 0) + (if (p i).swap = q then x i else 0) : ℝ) : ℂ) with hz
  have h1 : ∀ q ∈ T, q.1 + q.2 = s := by
    intro q hq
    rcases Finset.mem_union.1 hq with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h; exact hp i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h; rw [← hp i]; simp [add_comm]
  have h2 : ∀ q ∈ T, q.swap ∈ T := by
    intro q hq
    rcases Finset.mem_union.1 hq with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_left _ (by simp)
  have h3 : ∀ q, z q.swap = z q := by
    intro q
    refine Finset.sum_congr rfl fun i _ => ?_
    have a : p i = q.swap ↔ (p i).swap = q := ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [← h, Prod.swap_swap]⟩
    have b : (p i).swap = q.swap ↔ p i = q := Prod.swap_inj
    simp only [a, b, add_comm]
  have h4 := psd_local hs h1 h2 (z := z) h3
  have key : ∀ g : ℂ × ℂ → ℂ, ∑ q ∈ T, g q * z q = ∑ i, (x i : ℂ) * (g (p i) + g (p i).swap) := by
    intro g
    simp only [hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have m1 : p i ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have m2 : (p i).swap ∈ T := h2 _ m1
    have : ∀ q, g q * (((if p i = q then x i else 0) + (if (p i).swap = q then x i else 0) : ℝ) : ℂ) = (if p i = q then g q * x i else 0) + (if (p i).swap = q then g q * x i else 0) := by
      intro q; split_ifs <;> push_cast <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, m1, m2, if_true]; ring
  have hzr : ∀ q, (starRingEnd ℂ) (z q) = z q := by
    intro q; simp only [hz, map_sum, conj_ofReal]
  have e1 : ∑ q ∈ T, ∑ q' ∈ T, (vv q.1 q.2 (-q'.1) (-q'.2) : ℂ) * (z q * (starRingEnd ℂ) (z q')) = ((4 * ∑ i, ∑ j, x i * vv (p i).1 (p i).2 (-(p j).1) (-(p j).2) * x j : ℝ) : ℂ) := by
    have : ∀ q, ∑ q' ∈ T, (vv q.1 q.2 (-q'.1) (-q'.2) : ℂ) * (z q * (starRingEnd ℂ) (z q')) = (∑ j, (x j : ℂ) * (2 * vv q.1 q.2 (-(p j).1) (-(p j).2))) * z q := by
      intro q
      have h5 := key fun q' => (vv q.1 q.2 (-q'.1) (-q'.2) : ℂ)
      have h6 : ∀ j, (vv q.1 q.2 (-(p j).swap.1) (-(p j).swap.2) : ℂ) = vv q.1 q.2 (-(p j).1) (-(p j).2) := fun j => by
        rw [Prod.fst_swap, Prod.snd_swap, vv_swap34]
      simp only [h6, ← two_mul] at h5
      rw [← h5, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [hzr]; ring
    simp only [this]
    rw [key]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Prod.fst_swap, Prod.snd_swap, vv_swap12 (p i).1 (p i).2]; ring
  rw [e1, ofReal_re] at h4
  have e2 : star x ⬝ᵥ (Matrix.of fun i j => vv (p i).1 (p i).2 (-(p j).1) (-(p j).2)).mulVec x = ∑ i, ∑ j, x i * vv (p i).1 (p i).2 (-(p j).1) (-(p j).2) * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply, Pi.star_apply, star_trivial, mul_assoc]
  rw [e2]; linarith
lemma TSS_ms : MeasurableSet {t | TSS t} := by
  have : {t | TSS t} = {2 - √3, 1, 2, 3, 2 + √3, 4} := by ext t; simp [TSS]
  rw [this]; exact (Set.toFinite _).measurableSet
lemma TLL_ms : MeasurableSet {t | TLL t} := by
  have : {t | TLL t} = {1, 2 + √3, 4 + 2 * √3, 6 + 3 * √3, 7 + 4 * √3, 8 + 4 * √3} := by ext t; simp [TLL]
  rw [this]; exact (Set.toFinite _).measurableSet
lemma TSL_ms : MeasurableSet {t | TSL t} := by
  have : {t | TSL t} = {1, 2, 2 + √3, 4 + √3, 4 + 2 * √3, 5 + 2 * √3} := by ext t; simp [TSL]
  rw [this]; exact (Set.toFinite _).measurableSet

lemma sq_ms : Measurable fun p : ℂ × ℂ => ‖p.1 + p.2‖ ^ 2 := by fun_prop
lemma nr_ms (r : ℝ) : MeasurableSet {k : ℂ | ‖k‖ = r} := measurableSet_eq_fun measurable_norm measurable_const
lemma sS_ms : Measurable fun p : ℂ × ℂ => sS p.1 p.2 :=
  Measurable.ite ((measurable_fst (nr_ms 1)).inter ((measurable_snd (nr_ms 1)).inter (sq_ms TSS_ms.compl))) measurable_const measurable_const
lemma sL_ms : Measurable fun p : ℂ × ℂ => sL p.1 p.2 :=
  Measurable.ite ((measurable_fst (nr_ms q)).inter ((measurable_snd (nr_ms q)).inter (sq_ms TLL_ms.compl))) measurable_const measurable_const
lemma sM_ms : Measurable fun p : ℂ × ℂ => sM p.1 p.2 :=
  Measurable.ite ((((measurable_fst (nr_ms 1)).inter (measurable_snd (nr_ms q))).union ((measurable_fst (nr_ms q)).inter (measurable_snd (nr_ms 1)))).inter (sq_ms TSL_ms.compl)) measurable_const measurable_const

lemma s01 (k l : ℂ) : (sS k l = 0 ∨ sS k l = 1) ∧ (sL k l = 0 ∨ sL k l = 1) ∧ (sM k l = 0 ∨ sM k l = 1) := by
  unfold sS sL sM
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp
lemma s_le {k l : ℂ} (h : sS k l ≠ 0 ∨ sL k l ≠ 0 ∨ sM k l ≠ 0) : ‖k + l‖ ^ 2 ≤ 16 := by
  have h2 : ‖k‖ ≤ 2 ∧ ‖l‖ ≤ 2 := by
    have q2 : q ≤ 2 := by have := q_bounds.2; linarith
    rcases h with h | h | h
    · obtain ⟨a, b⟩ := sS_ne h; rw [a, b]; norm_num
    · obtain ⟨a, b⟩ := sL_ne h; rw [a, b]; exact ⟨q2, q2⟩
    · rcases sM_ne h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      · exact ⟨by norm_num, q2⟩
      · exact ⟨q2, by norm_num⟩
  have h3 := norm_add_le k l
  have h4 := norm_nonneg (k + l)
  nlinarith

lemma cont_gens : Continuous genA ∧ Continuous genB ∧ Continuous genC ∧ Continuous genD ∧ Continuous genS ∧ Continuous genL ∧ Continuous genM := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold genA; fun_prop
  · unfold genB; fun_prop
  · unfold genC; fun_prop
  · unfold genD; fun_prop
  · unfold genS; fun_prop
  · unfold genL; fun_prop
  · unfold genM; fun_prop
lemma BMs : BM fA ∧ BM fB ∧ BM fC ∧ BM fD ∧ BM gS ∧ BM gL ∧ BM gM := by
  obtain ⟨a, b, c, d, e, f, g⟩ := cont_gens
  exact ⟨(BM.of_cont a).add (BM.corr _), (BM.of_cont b).add (BM.corr _), (BM.of_cont c).add (BM.corr _), (BM.of_cont d).add (BM.corr _),
    (BM.of_cont e).add (BM.corr _), (BM.of_cont f).add (BM.corr _), (BM.of_cont g).add (BM.corr _)⟩

lemma ww_meas {α : Type*} [MeasurableSpace α] {t a b c a' b' c' : α → ℝ} {o : α → Prop} (ht : Measurable t) (s1 : Measurable a) (s2 : Measurable b) (s3 : Measurable c)
    (s4 : Measurable a') (s5 : Measurable b') (s6 : Measurable c') (hO : MeasurableSet {x | o x}) :
    Measurable fun x => ww (t x) (a x) (b x) (c x) (a' x) (b' x) (c' x) (o x) := by
  classical
  obtain ⟨⟨fa, -⟩, ⟨fb, -⟩, ⟨fc, -⟩, ⟨fd, -⟩, ⟨ge, -⟩, ⟨gf, -⟩, ⟨gg, -⟩⟩ := BMs
  have h1 := fa.comp ht
  have h2 := fb.comp ht
  have h3 := fc.comp ht
  have h4 := fd.comp ht
  have h5 := ge.comp ht
  have h6 := gf.comp ht
  have h7 := gg.comp ht
  have h8 : Measurable fun x => if o x then gM (t x) - fD (t x) else 0 := Measurable.ite hO (h7.sub h4) measurable_const
  have e : (fun x => ww (t x) (a x) (b x) (c x) (a' x) (b' x) (c' x) (o x)) = fun x => gS (t x) * (a x * a' x) + gL (t x) * (b x * b' x) + fC (t x) * (a x * b' x + b x * a' x)
      + fA (t x) * (a x * c' x + c x * a' x) + fB (t x) * (b x * c' x + c x * b' x) + (fD (t x) + if o x then gM (t x) - fD (t x) else 0) * (c x * c' x) := by
    funext x; unfold ww; congr
  rw [e]
  exact ((((((h5.mul (s1.mul s4)).add (h6.mul (s2.mul s5))).add (h3.mul ((s1.mul s5).add (s2.mul s4)))).add
    (h1.mul ((s1.mul s6).add (s3.mul s4)))).add (h2.mul ((s2.mul s6).add (s3.mul s5)))).add ((h4.add h8).mul (s3.mul s6)))

lemma vv_meas : Measurable fun x : W4 => vv (x 0) (x 1) (x 2) (x 3) := by
  classical
  have p1 : Measurable fun x : W4 => (x 0, x 1) := (measurable_pi_apply (0 : Fin 4)).prodMk (measurable_pi_apply (1 : Fin 4))
  have p2 : Measurable fun x : W4 => (x 2, x 3) := (measurable_pi_apply (2 : Fin 4)).prodMk (measurable_pi_apply (3 : Fin 4))
  have e1 : ∀ i j : Fin 4, MeasurableSet {x : W4 | x i = -x j} := fun i j => measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j).neg
  have hO : MeasurableSet {x : W4 | Opp (x 0) (x 1) (x 2) (x 3)} := ((e1 2 0).inter (e1 3 1)).union ((e1 2 1).inter (e1 3 0))
  have h0 : MeasurableSet {x : W4 | x 0 + x 1 = 0} := measurableSet_eq_fun ((measurable_pi_apply (0 : Fin 4)).add (measurable_pi_apply (1 : Fin 4))) measurable_const
  have h := ww_meas (sq_ms.comp p1) (sS_ms.comp p1) (sL_ms.comp p1) (sM_ms.comp p1) (sS_ms.comp p2) (sL_ms.comp p2) (sM_ms.comp p2) hO
  have e : (fun x : W4 => vv (x 0) (x 1) (x 2) (x 3)) = fun x : W4 => if x 0 + x 1 = 0 then 0 else ww (‖x 0 + x 1‖ ^ 2) (sS (x 0) (x 1)) (sL (x 0) (x 1)) (sM (x 0) (x 1)) (sS (x 2) (x 3)) (sL (x 2) (x 3)) (sM (x 2) (x 3))
      (Opp (x 0) (x 1) (x 2) (x 3)) := by
    funext x; unfold vv; congr
  rw [e]
  exact Measurable.ite h0 measurable_const h

open Classical in
lemma vv_bdd : ∃ C : ℝ, ∀ k l m n, |vv k l m n| ≤ C := by
  obtain ⟨⟨-, A, a⟩, ⟨-, B, b⟩, ⟨-, C, c⟩, ⟨-, D, d⟩, ⟨-, E, e⟩, ⟨-, F, f⟩, ⟨-, G, g⟩⟩ := BMs
  have A0 := (abs_nonneg _).trans (a 0 le_rfl (by norm_num))
  have B0 := (abs_nonneg _).trans (b 0 le_rfl (by norm_num))
  have C0 := (abs_nonneg _).trans (c 0 le_rfl (by norm_num))
  have D0 := (abs_nonneg _).trans (d 0 le_rfl (by norm_num))
  have E0 := (abs_nonneg _).trans (e 0 le_rfl (by norm_num))
  have F0 := (abs_nonneg _).trans (f 0 le_rfl (by norm_num))
  have G0 := (abs_nonneg _).trans (g 0 le_rfl (by norm_num))
  refine ⟨E + F + 2 * C + 2 * A + 2 * B + (D + (G + D)), fun k l m n => ?_⟩
  have hT : 0 ≤ E + F + 2 * C + 2 * A + 2 * B + (D + (G + D)) := by positivity
  unfold vv
  split_ifs with h0
  · rw [abs_zero]; exact hT
  by_cases hz : sS k l ≠ 0 ∨ sL k l ≠ 0 ∨ sM k l ≠ 0
  · have t0 : 0 ≤ ‖k + l‖ ^ 2 := by positivity
    have t1 := s_le hz
    have m1 : ∀ {u v U : ℝ}, |u| ≤ U → |v| ≤ 1 → |u * v| ≤ U := fun {u v U} hu hv => by
      rw [abs_mul]; exact (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)).trans (by rw [mul_one])
    have m2 : ∀ {u v U : ℝ}, |u| ≤ U → |v| ≤ 2 → |u * v| ≤ 2 * U := fun {u v U} hu hv => by
      rw [abs_mul]; exact (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)).trans (by linarith)
    have o1 : ∀ {u v : ℝ}, (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) → |u * v| ≤ 1 := by
      rintro u v (rfl | rfl) (rfl | rfl) <;> norm_num
    have o2 : ∀ {u v u' v' : ℝ}, (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) → (u' = 0 ∨ u' = 1) → (v' = 0 ∨ v' = 1) → |u * v + u' * v'| ≤ 2 := by
      rintro u v u' v' h1 h2 h3 h4
      exact (abs_add_le _ _).trans ((add_le_add (o1 h1 h2) (o1 h3 h4)).trans (by norm_num))
    obtain ⟨x1, x2, x3⟩ := s01 k l
    obtain ⟨y1, y2, y3⟩ := s01 m n
    have i1 : |if Opp k l m n then gM (‖k + l‖ ^ 2) - fD (‖k + l‖ ^ 2) else 0| ≤ G + D := by
      split_ifs
      · exact (abs_sub _ _).trans (add_le_add (g _ t0 t1) (d _ t0 t1))
      · rw [abs_zero]; positivity
    unfold ww
    refine (abs_add_le _ _).trans (add_le_add ?_ (m1 ((abs_add_le _ _).trans (add_le_add (d _ t0 t1) i1)) (o1 x3 y3)))
    refine (abs_add_le _ _).trans (add_le_add ?_ (m2 (b _ t0 t1) (o2 x2 y3 x3 y2)))
    refine (abs_add_le _ _).trans (add_le_add ?_ (m2 (a _ t0 t1) (o2 x1 y3 x3 y1)))
    refine (abs_add_le _ _).trans (add_le_add ?_ (m2 (c _ t0 t1) (o2 x1 y2 x2 y1)))
    exact (abs_add_le _ _).trans (add_le_add (m1 (e _ t0 t1) (o1 x1 y1)) (m1 (f _ t0 t1) (o1 x2 y2)))
  · push Not at hz
    obtain ⟨h1, h2, h3⟩ := hz
    simp only [ww, h1, h2, h3, zero_mul, mul_zero, add_zero, abs_zero]; exact hT

/-- the certificate for `κ = 17/20` -/
theorem vv_cert : ACert (17 / 20) vv where
  meas := vv_meas
  bdd := by obtain ⟨C, hC⟩ := vv_bdd; exact ⟨C, fun x => hC _ _ _ _⟩
  swap34 := vv_swap34
  swap12 := vv_swap12
  opp := fun k l m n h => by simp [vv, h]
  tied := fun k l m n hk hl h => vv_tied hk hl h
  c1 := fun s hs p hp => vv_psd hs p hp
  c2 := fun k l h => by
    have := vv_opp_add h.1 h.2.1 h.neg_ne.1 h.neg_ne.2
    linarith
  c3 := fun k l m n h => VV_good h
end Dodecagonal
