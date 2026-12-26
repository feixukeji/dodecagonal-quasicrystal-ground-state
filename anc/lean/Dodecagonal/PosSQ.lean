import Dodecagonal.Pos

/-! # `Σ_t ≥ 0` -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Rep
open scoped SchwartzMap InnerProductSpace ENNReal

lemma rr_bds : 3.7320508 < rr ∧ rr < 3.7320509 := by
  unfold rr
  have h1 : (1.7320508 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √3 < (1.7320509 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor <;> linarith

/-- the cut-offs near the two shells -/
noncomputable def cut1 : Cut0 := rcut 1 (1 / 100000) (2 / 100000) (by norm_num) (by norm_num)
noncomputable def cutr : Cut0 := rcut rr (1 / 100000) (2 / 100000) (by norm_num) (by norm_num)

lemma nsq_add (p s : ℂ) : ‖p + s‖ ^ 2 = ‖p‖ ^ 2 + ‖s‖ ^ 2 + 2 * ⟪p, s⟫_ℝ := by rw [norm_add_sq_real]; ring
lemma inner_bd (p s : ℂ) : |⟪p, s⟫_ℝ| ≤ ‖p‖ * ‖s‖ := abs_real_inner_le_norm p s

/-- the frequency ranges of the three components -/
def ShA : Set ℂ := {k | ‖k‖ ^ 2 ≤ 4001 / 1000}
def Sq : Set ℂ := {k | ‖k‖ ^ 2 ≤ 14929 / 1000}
def Ss : Set ℂ := {k | 868 / 1000 ≤ ‖k‖ ^ 2 ∧ ‖k‖ ^ 2 ≤ 8596 / 1000}
lemma nsq_cont : Continuous fun k : ℂ => ‖k‖ ^ 2 := continuous_norm.pow 2
lemma mS1 : MeasurableSet ShA := (isClosed_le nsq_cont continuous_const).measurableSet
lemma mSq : MeasurableSet Sq := (isClosed_le nsq_cont continuous_const).measurableSet
lemma mSs : MeasurableSet Ss := ((isClosed_le continuous_const nsq_cont).inter (isClosed_le nsq_cont continuous_const)).measurableSet

lemma ind_poly {S : Set ℂ} (hS : MeasurableSet S) {C : ℝ} (h : ∀ k ∈ S, ‖k‖ ^ 2 ≤ C) (F : Polynomial ℝ) : Bmr (S.indicator (rm F)) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).exists_bound_of_continuousOn F.continuous.continuousOn
  refine ⟨((F.continuous.comp nsq_cont).measurable).indicator hS, |B|, fun k => ?_⟩
  by_cases hk : k ∈ S
  · rw [indicator_of_mem hk]; exact (hB _ ⟨sq_nonneg _, h k hk⟩).trans (le_abs_self _)
  · rw [indicator_of_notMem hk, abs_zero]; exact abs_nonneg _

section main
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {a b f g h : smAlg Ω}

/-- two real fields with frequencies near the two circles -/
structure Near2 (a b : smAlg Ω) : Prop where
  ra : cj a = a
  rb : cj b = b
  pa : Rp cut1 a
  pb : Rp cutr b

lemma con_aa (hf : Rp cut1 f) (hg : Rp cut1 g) : (R2 P).Con (cl P (f * g)) ShA := by
  refine (con_mul (m₃ := rcut 0 (40001 / 10000) (4001 / 1000) (by norm_num) (by norm_num)) hf hg (c := 1) fun p s hp hs => rcut_one ?_).mono fun k hk => ?_
  · have h1 := abs_lt.1 (rcut_ne hp)
    have h2 := abs_lt.1 (rcut_ne hs)
    have h3 := abs_le.1 (inner_bd p s)
    rw [sub_zero, abs_of_nonneg (sq_nonneg _), nsq_add]
    nlinarith [sq_nonneg (‖p‖ - ‖s‖)]
  · have := rcut_ne_one hk
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at this
    exact this.le
lemma con_bb (hf : Rp cutr f) (hg : Rp cutr g) : (R2 P).Con (cl P (f * g)) Sq := by
  refine (con_mul (m₃ := rcut 0 (149285 / 10000) (14929 / 1000) (by norm_num) (by norm_num)) hf hg (c := 1) fun p s hp hs => rcut_one ?_).mono fun k hk => ?_
  · have h1 := abs_lt.1 (rcut_ne hp)
    have h2 := abs_lt.1 (rcut_ne hs)
    have h3 := abs_le.1 (inner_bd p s)
    rw [sub_zero, abs_of_nonneg (sq_nonneg _), nsq_add]
    nlinarith [sq_nonneg (‖p‖ - ‖s‖), rr_bds.2]
  · have := rcut_ne_one hk
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at this
    exact this.le
lemma con_ab (hf : Rp cut1 f) (hg : Rp cutr g) : (R2 P).Con (cl P (f * g)) Ss := by
  refine (con_mul (m₃ := rcut (4732 / 1000) (38639 / 10000) (3864 / 1000) (by norm_num) (by norm_num)) hf hg (c := 1) fun p s hp hs => rcut_one ?_).mono fun k hk => ?_
  · have h1 := abs_lt.1 (rcut_ne hp)
    have h2 := abs_lt.1 (rcut_ne hs)
    have h3 := abs_le.1 (inner_bd p s)
    have h4 := rr_bds
    have h5 : ‖p‖ * ‖s‖ ≤ 1.9319 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      rw [mul_pow]
      nlinarith [sq_nonneg ‖p‖, sq_nonneg ‖s‖]
    rw [nsq_add, abs_le]
    constructor <;> linarith
  · have := abs_lt.1 (rcut_ne_one hk)
    constructor <;> linarith
lemma con_a (hf : Rp cut1 f) : (R2 P).Con (cl P f) {k | |‖k‖ ^ 2 - 1| < 2 / 100000} := hf.con.mono fun k hk => rcut_ne_one hk
lemma con_b (hf : Rp cutr f) : (R2 P).Con (cl P f) {k | |‖k‖ ^ 2 - rr| < 2 / 100000} := hf.con.mono fun k hk => rcut_ne_one hk

lemma tr_zero {s : Set ℂ} (hs : MeasurableSet s) (h : (R2 P).Con (cl P f) s) (h0 : (0 : ℂ) ∉ s) : (fieldTr P).tr f = 0 := by
  rw [tr_inner]
  exact con_orth (measurableSet_singleton 0) hs (Set.disjoint_singleton_left.2 h0) con_one h
lemma zero_Ss : (0 : ℂ) ∉ Ss := fun h => by have := h.1; norm_num at this
lemma Ss_a : {k : ℂ | |‖k‖ ^ 2 - 1| < 2 / 100000} ⊆ Ss := fun k hk => by
  have := abs_lt.1 (show |‖k‖ ^ 2 - 1| < 2 / 100000 from hk); constructor <;> linarith
lemma Ss_b : {k : ℂ | |‖k‖ ^ 2 - rr| < 2 / 100000} ⊆ Ss := fun k hk => by
  have := abs_lt.1 (show |‖k‖ ^ 2 - rr| < 2 / 100000 from hk); have := rr_bds; constructor <;> linarith
lemma S1_Ss_a : {k : ℂ | |‖k‖ ^ 2 - 1| < 2 / 100000} ⊆ ShA := fun k hk => by
  have := abs_lt.1 (show |‖k‖ ^ 2 - 1| < 2 / 100000 from hk); show ‖k‖ ^ 2 ≤ 4001 / 1000; linarith
lemma S1_Ss_b : {k : ℂ | |‖k‖ ^ 2 - rr| < 2 / 100000} ⊆ ShA := fun k hk => by
  have := abs_lt.1 (show |‖k‖ ^ 2 - rr| < 2 / 100000 from hk); have := rr_bds; show ‖k‖ ^ 2 ≤ 4001 / 1000; linarith
lemma S1_Sq : ShA ⊆ Sq := fun k hk => by
  have : ‖k‖ ^ 2 ≤ 4001 / 1000 := hk
  show ‖k‖ ^ 2 ≤ 14929 / 1000; linarith
lemma zero_S1 : ({0} : Set ℂ) ⊆ ShA := fun k hk => by
  rw [mem_singleton_iff] at hk; subst hk; show ‖(0 : ℂ)‖ ^ 2 ≤ 4001 / 1000; norm_num

variable {L T : ℝ} (Ce : Cert L T)

theorem GQ_pos (hf : cj f = f) (hg : cj g = g) (cf : (R2 P).Con (cl P f) ShA) (cg : (R2 P).Con (cl P g) Sq) (ch : (R2 P).Con (cl P h) Ss) :
    ∀ hh : cj h = h, 0 ≤ (Ce.GQ (fieldTr P) f g h).re := by
  intro hh
  have b1 : ∀ F, Bmr (ShA.indicator (rm F)) := ind_poly mS1 fun k hk => hk
  have b2 : ∀ F, Bmr (Sq.indicator (rm F)) := ind_poly mSq fun k hk => hk
  have b3 : ∀ F, Bmr (Ss.indicator (rm F)) := ind_poly mSs fun k hk => hk.2
  have ml : ∀ (F : Polynomial ℝ) (u : smAlg Ω), MemLp (fun k => ((rm F k : ℝ) : ℂ)) 2 ((R2 P).spec (cl P u)) := fun F u => (op_sp (P := P) F u).1
  have m2 : ∀ {s t : Set ℂ} (F : Polynomial ℝ), MeasurableSet s → MeasurableSet t → Measurable ((s ∩ t).indicator (rm F)) := fun F hs ht =>
    ((F.continuous.comp nsq_cont).measurable).indicator (hs.inter ht)
  rw [Cert.GQ, bl_inner _ hf, bl_inner _ hg, bl_inner _ hh, bl_inner _ hf, bl_inner _ hf, bl_inner _ hg]
  rw [cf.mask mS1 mS1 cf (ml _ _) (b1 _), cg.mask mSq mSq cg (ml _ _) (b2 _), ch.mask mSs mSs ch (ml _ _) (b3 _),
    cf.mask mS1 mSq cg (ml _ _) (b2 _), cf.mask mS1 mSs ch (ml _ _) (b3 _), cg.mask mSq mSs ch (ml _ _) (b3 _)]
  refine (R2 P).matpos (by rw [inter_self]; exact b1 _) (by rw [inter_self]; exact b2 _) (by rw [inter_self]; exact b3 _) (m2 _ mS1 mSq) (m2 _ mS1 mSs) (m2 _ mSq mSs) (fun k x y z => ?_) _ _ _
  have hp := Ce.posM (‖k‖ ^ 2) (ShA.indicator (fun _ => x) k) (Sq.indicator (fun _ => y) k) (Ss.indicator (fun _ => z) k) (sq_nonneg _)
    (fun h => by by_contra h'; exact h (indicator_of_notMem h' _)) (fun h => by by_contra h'; exact h (indicator_of_notMem h' _))
    (fun h => by by_contra h'; exact h (indicator_of_notMem h' _))
  refine hp.trans_eq ?_
  by_cases h1 : k ∈ ShA <;> by_cases h2 : k ∈ Sq <;> by_cases h3 : k ∈ Ss <;>
    simp only [indicator_of_mem, indicator_of_notMem, mem_inter_iff, h1, h2, h3, and_self, and_true, and_false, not_false_eq_true, rm, Cert.P11, Cert.Pqq, Cert.P1q, mul_zero, zero_mul, add_zero] <;> ring

theorem jj_pos (n : Near2 a b) : 0 ≤ (-(fieldTr P).bl Ce.pδ ((fieldTr P).jj a b) ((fieldTr P).jj a b)).re := by
  set J := (fieldTr P).jj a b with hJ
  have h1 : cj J = (-1 : ℂ) • J := by rw [hJ, cj_jj, n.ra, n.rb]
  have hc : (R2 P).Con (cl P J) Ss := by
    rw [hJ, jj_eq, sub_eq_add_neg, ← neg_one_smul ℂ, map_add, map_smul]
    exact (con_ab (n.pa.derL _ _) (n.pb.derL _ _)).add mSs ((con_ab (n.pa.derL _ _) (n.pb.derL _ _)).smul mSs _)
  have h2 : (-(fieldTr P).bl Ce.pδ J J) = ⟪cl P J, (R2 P).sp (cl P J) fun k => ((Ce.pδ.eval (‖k‖ ^ 2) : ℝ) : ℂ)⟫_ℂ := by
    rw [← (op_sp (P := P) Ce.pδ J).2, inner_cl, h1, smul_mul_assoc, map_smul, DiffTr.bl, mul_comm J, neg_one_smul]; rfl
  rw [h2]
  conv_rhs => rw [← (R2 P).sp_one (f := cl P J)]
  have h3 := (R2 P).inner_sp (f := cl P J) (m := fun _ => 1) (memLp_const 1) (op_sp (P := P) Ce.pδ J).1
  rw [(R2 P).sp_one] at h3 ⊢
  rw [h3]
  simp only [map_one, one_mul]
  rw [integral_complex_ofReal, ofReal_re]
  exact integral_nonneg_of_ae (Eventually.mono hc fun k hk => Ce.posδ _ hk.1 hk.2)

theorem ZQ_pos (n : Near2 a b) : 0 ≤ (Ce.ZQ (fieldTr P) a b).re := by
  rw [Cert.ZQ, re_sum]
  refine Finset.sum_nonneg fun m _ => ?_
  set u := (fieldTr P).op Ce.c ((fieldTr P).zm 1 false m a a) with hu
  set v := (fieldTr P).op Ce.c ((fieldTr P).zm (1 / rr) false m b b) with hv
  have e1 : (fieldTr P).op Ce.c ((fieldTr P).zm 1 true m a a) = cj u := by rw [hu, cj_op, cj_zm, n.ra]; rfl
  have e2 : (fieldTr P).op Ce.c ((fieldTr P).zm (1 / rr) true m b b) = cj v := by rw [hv, cj_op, cj_zm, n.rb]; rfl
  have tr_i : ∀ x y : smAlg Ω, (fieldTr P).tr (x * cj y) = ⟪cl P y, cl P x⟫_ℂ := fun x y => by rw [inner_cl, mul_comm]; rfl
  simp only [bl_sq]
  rw [e1, e2, ← hu, ← hv, mul_comm (cj u) v, tr_i, tr_i, tr_i, tr_i]
  have h1 : (⟪cl P u, cl P u⟫_ℂ).re = ‖cl P u‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : (⟪cl P v, cl P v⟫_ℂ).re = ‖cl P v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h3 : (⟪cl P u, cl P v⟫_ℂ).re = (⟪cl P v, cl P u⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  have h4 : |(⟪cl P v, cl P u⟫_ℂ).re| ≤ ‖cl P v‖ * ‖cl P u‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  simp only [add_re, re_ofReal_mul, h1, h2, h3]
  have k1 := Ce.posK m ‖cl P u‖ ‖cl P v‖
  have k2 := Ce.posK m ‖cl P u‖ (-‖cl P v‖)
  have h5 := abs_le.1 h4
  rcases le_total 0 (Ce.κm m) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h5.1 h]
  · nlinarith [mul_le_mul_of_nonpos_left h5.2 h]

/-- **`Σ_t ≥ 0`** -/
theorem SQ_pos (n : Near2 a b) : 0 ≤ (Ce.SQ (fieldTr P) a b).re := by
  set A := ‖cl P a‖ ^ 2 with hA
  set B := ‖cl P b‖ ^ 2 with hB
  have tA : (fieldTr P).tr (a * a) = (A : ℂ) := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (cl P a)
    rw [inner_cl, n.ra] at h1
    rw [hA]; push_cast; exact h1
  have tB : (fieldTr P).tr (b * b) = (B : ℂ) := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (cl P b)
    rw [inner_cl, n.rb] at h1
    rw [hB]; push_cast; exact h1
  have ca := con_a (P := P) n.pa
  have cb := con_b (P := P) n.pb
  have cs : (R2 P).Con (cl P (a + b)) ShA := by rw [map_add]; exact (ca.mono S1_Ss_a).add mS1 (cb.mono S1_Ss_b)
  have cs' : (R2 P).Con (cl P (a + b)) Ss := by rw [map_add]; exact (ca.mono Ss_a).add mSs (cb.mono Ss_b)
  have rs : cj (a + b) = a + b := by rw [cj_add, n.ra, n.rb]
  have ts : (fieldTr P).tr (a + b) = 0 := tr_zero mSs cs' zero_Ss
  set x := a * a + (-2 : ℂ) • (a + b) + (-(A : ℂ)) • (1 : smAlg Ω) with hx
  set y := b * b + (-2 : ℂ) • (a + b) + (-(B : ℂ)) • (1 : smAlg Ω) with hy
  set z := (2 : ℂ) • (a * b) + (-4 : ℂ) • (a + b) with hz
  have cz : (R2 P).Con (cl P z) Ss := by
    rw [hz, map_add, map_smul, map_smul]; exact ((con_ab n.pa n.pb).smul mSs _).add mSs (cs'.smul mSs _)
  have cx : (R2 P).Con (cl P x) ShA := by
    rw [hx, map_add, map_add, map_smul, map_smul]
    exact ((con_aa n.pa n.pa).add mS1 (cs.smul mS1 _)).add mS1 ((con_one.mono zero_S1).smul mS1 _)
  have cy : (R2 P).Con (cl P y) Sq := by
    rw [hy, map_add, map_add, map_smul, map_smul]
    exact ((con_bb n.pb n.pb).add mSq ((cs.mono S1_Sq).smul mSq _)).add mSq (((con_one.mono zero_S1).mono S1_Sq).smul mSq _)
  have rx : cj x = x := by
    rw [hx]; simp only [cj_add, cj_smul, cj_mul, cj_one, n.ra, n.rb, map_neg, conj_ofReal, map_ofNat]
  have ry : cj y = y := by
    rw [hy]; simp only [cj_add, cj_smul, cj_mul, cj_one, n.ra, n.rb, map_neg, conj_ofReal, map_ofNat]
  have rz : cj z = z := by
    rw [hz]; simp only [cj_add, cj_smul, cj_mul, n.ra, n.rb, map_neg, map_ofNat]
  have tx : (fieldTr P).tr x = 0 := by
    rw [hx, map_add, map_add, map_smul, map_smul, tA, ts, tr_one]; simp
  have ty : (fieldTr P).tr y = 0 := by
    rw [hy, map_add, map_add, map_smul, map_smul, tB, ts, tr_one]; simp
  have tz : (fieldTr P).tr z = 0 := tr_zero mSs cz zero_Ss
  have ex : a * a + (-2 : ℂ) • (a + b) = x + (A : ℂ) • (1 : smAlg Ω) := by rw [hx]; module
  have ey : b * b + (-2 : ℂ) • (a + b) = y + (B : ℂ) • (1 : smAlg Ω) := by rw [hy]; module
  have o1 : ∀ (F : Polynomial ℝ) (u : smAlg Ω), (fieldTr P).bl F 1 u = (F.eval 0 : ℝ) * (fieldTr P).tr u := by
    intro F u; rw [DiffTr.bl, op_one', smul_mul_assoc, map_smul, one_mul, smul_eq_mul]
  have o2 : ∀ (F : Polynomial ℝ) (u : smAlg Ω), (fieldTr P).bl F u 1 = (F.eval 0 : ℝ) * (fieldTr P).tr u := by
    intro F u; rw [DiffTr.bl_symm, o1]
  have hG : Ce.GQ (fieldTr P) (a * a + (-2 : ℂ) • (a + b)) (b * b + (-2 : ℂ) • (a + b)) z
      = Ce.GQ (fieldTr P) x y z + ((Ce.P11.eval 0 * A ^ 2 + Ce.Pqq.eval 0 * B ^ 2 + 2 * Ce.P1q.eval 0 * (A * B) : ℝ) : ℂ) := by
    have tx' : (fieldTr P).tr (x + (A : ℂ) • (1 : smAlg Ω)) = A := by rw [map_add, map_smul, tx, tr_one, zero_add, smul_eq_mul, mul_one]
    have ty' : (fieldTr P).tr (y + (B : ℂ) • (1 : smAlg Ω)) = B := by rw [map_add, map_smul, ty, tr_one, zero_add, smul_eq_mul, mul_one]
    rw [ex, ey]
    simp only [Cert.GQ, DiffTr.bl_add_left, DiffTr.bl_add_right, DiffTr.bl_smul_left, DiffTr.bl_smul_right, o1, o2, tx, ty, tz, tx', ty', tr_one]
    push_cast; ring
  have q1 := GQ_pos (P := P) Ce rx ry cx cy cz rz
  have q2 := jj_pos (P := P) Ce n
  have q3 := ZQ_pos (P := P) Ce n
  have q4 := Ce.posY A B
  have e : Ce.SQ (fieldTr P) a b = Ce.GQ (fieldTr P) x y z + (-(fieldTr P).bl Ce.pδ ((fieldTr P).jj a b) ((fieldTr P).jj a b)) + Ce.ZQ (fieldTr P) a b
      + ((Ce.P11.eval 0 * A ^ 2 + Ce.Pqq.eval 0 * B ^ 2 + 2 * Ce.P1q.eval 0 * (A * B) + 2 * Ce.b1 * A + 2 * Ce.bq * B + (1128 * T - 96 * L) : ℝ) : ℂ) := by
    rw [Cert.SQ, ← hz, hG, tA, tB, tr_one]; push_cast; ring
  rw [e]
  simp only [add_re, ofReal_re]
  simp only [Cert.P11, Cert.Pqq, Cert.P1q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Ce.c0, one_pow, one_mul] at q4 ⊢
  linarith
end main
end Dodecagonal
