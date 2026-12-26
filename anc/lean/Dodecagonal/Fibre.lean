import Dodecagonal.Leibniz

/-! # Products of fields on the unit circle as multipliers of `φ²`

For a field `f` on the unit circle the vector `(U_{-y} f)(U_y f)` is, away from frequency zero, the image of `f²`
under the multiplier `s ↦ cos β_y(s)`, `β_y(s) = √(4 - |s|²) ⟪s, iy⟫ / |s|`. -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}
  {f : X} {m : ℂ → ℂ}

/-- the indicator of the origin -/
noncomputable def ind0 (k : ℂ) : ℂ := (prof₀ 0 k : ℝ)
lemma ind0_zero : ind0 0 = 1 := by simp [ind0, prof₀]
lemma ind0_ne {k : ℂ} (h : k ≠ 0) : ind0 k = 0 := by rw [ind0, prof₀_of_ne h]; simp

lemma atom_zero_sp (h : MemLp m 2 (R.spec f)) :
    MemLp (fun k => ind0 k * m k) 2 (R.spec f) ∧ R.atom 0 (R.sp f m) = R.sp f fun k => ind0 k * m k := by
  have h1 := R.tendsto_atom 0 (R.sp f m)
  have h2 : ∀ n : ℝ, R.op (gam n) (chr 0) (R.sp f m) = R.sp f fun k => (prof 0 n k : ℂ) * m k := by
    intro n
    rw [R.op_sp (chr_integrable _ 0) h]
    congr 1; funext k; rw [ft_gam_prof]
  simp only [h2] at h1
  refine R.sp_lim (fun n => ?_) h1 (Eventually.of_forall fun k => ?_)
  · refine R.bdd_memLp (B := 1) (Complex.continuous_ofReal.comp (prof_continuous 0 n)).aestronglyMeasurable (fun k => ?_) h
    rw [Complex.norm_real, Real.norm_of_nonneg (prof_pos 0 n k).le]; exact prof_le 0 n k
  · exact ((Complex.continuous_ofReal.tendsto _).comp (prof_tendsto 0 k)).mul_const _

/-- the part of `b` without its mean is `q(D) f` -/
structure Rp (f b : X) (q : ℂ → ℂ) : Prop where
  mem : MemLp q 2 (R.spec f)
  zero : q 0 = 0
  eq : b - R.atom 0 b = R.sp f q

lemma Rp.self : R.Rp f f fun k => 1 - ind0 k := by
  obtain ⟨m1, e1⟩ := atom_zero_sp (R := R) (f := f) (m := fun _ => 1) (memLp_const 1)
  simp only [mul_one, R.sp_one] at m1 e1
  refine ⟨(memLp_const 1).sub m1, by rw [ind0_zero, sub_self], ?_⟩
  rw [R.sp_sub (memLp_const 1) m1, R.sp_one, ← e1]

lemma Rp.congr {b : X} {q q' : ℂ → ℂ} (h : R.Rp f b q) (e : ∀ k, q k = q' k) : R.Rp f b q' := by
  rwa [← funext e]

lemma Rp.sub {b c : X} {q r : ℂ → ℂ} (h : R.Rp f b q) (h' : R.Rp f c r) : R.Rp f (b - c) fun k => q k - r k := by
  refine ⟨h.mem.sub h'.mem, by rw [h.zero, h'.zero, sub_zero], ?_⟩
  rw [R.sp_sub h.mem h'.mem, ← h.eq, ← h'.eq, atom_sub]; abel

lemma Rp.add {b c : X} {q r : ℂ → ℂ} (h : R.Rp f b q) (h' : R.Rp f c r) : R.Rp f (b + c) fun k => q k + r k := by
  refine ⟨h.mem.add h'.mem, by rw [h.zero, h'.zero, add_zero], ?_⟩
  rw [R.sp_add h.mem h'.mem, ← h.eq, ← h'.eq, atom_add]; abel

lemma Rp.smul {b : X} {q : ℂ → ℂ} (h : R.Rp f b q) (c : ℂ) : R.Rp f (c • b) fun k => c * q k := by
  refine ⟨h.mem.const_mul c, by rw [h.zero, mul_zero], ?_⟩
  rw [R.sp_smul h.mem, ← h.eq, atom_smul, smul_sub]

lemma atom_D {b : X} (h : R.Smooth b) (v : ℂ) : R.atom 0 (R.D v b) = 0 :=
  R.atom_eq_of (Submodule.zero_mem _) fun e he => by
    rw [inner_eig_D he h, inner_zero_left, inner_zero_right]; simp

lemma dsym_zero (v : ℂ) : dsym v 0 = 0 := by simp [dsym]

lemma Rp.D {b : X} {q : ℂ → ℂ} (h : R.Rp f b q) (hb : R.Smooth b) (v : ℂ) : R.Rp f (R.D v b) fun k => dsym v k * q k := by
  have h1 : R.HasD v (R.sp f q) (R.D v b) := by
    rw [← h.eq]
    have h2 := (hasD_of_smooth hb v).sub (hasD_of_smooth (eig_smooth (R.atom_mem 0 b)) v)
    rwa [eig_D (R.atom_mem 0 b), inner_zero_left, ofReal_zero, zero_mul, zero_smul, sub_zero] at h2
  obtain ⟨m', e⟩ := HasD.sp R h.mem h1
  exact ⟨m', by rw [dsym_zero, zero_mul], by rw [atom_D hb, sub_zero, e]⟩

lemma dsym_sq_add (k : ℂ) : dsym 1 k * dsym 1 k + dsym I k * dsym I k = -((‖k‖ ^ 2 : ℝ) : ℂ) := by
  have e3 : ⟪k, (1:ℂ)⟫_ℝ = k.re := by simp [Complex.inner]
  have e4 : ⟪k, I⟫_ℝ = k.im := by simp [Complex.inner]
  have h9 : ‖k‖ ^ 2 = k.re ^ 2 + k.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [dsym, dsym, e3, e4, h9]; push_cast
  linear_combination ((k.re : ℂ) ^ 2 + (k.im : ℂ) ^ 2) * I_sq

lemma Rp.lap {b : R.Sm} {q : ℂ → ℂ} (h : R.Rp f b.1 q) : R.Rp f (Lap b).1 fun k => -((‖k‖ ^ 2 : ℝ) : ℂ) * q k := by
  have h1 := ((h.D b.2 1).D (b.2.D 1) 1).add ((h.D b.2 I).D (b.2.D I) I)
  refine h1.congr fun k => ?_
  rw [← dsym_sq_add]; ring

lemma dsym_norm_le (v k : ℂ) : ‖dsym v k‖ ≤ ‖v‖ * ‖k‖ := by
  rw [dsym, norm_mul, norm_I, mul_one, Complex.norm_real, mul_comm]; exact norm_inner_le_norm k v

/-- inverting the Laplacian away from frequency zero -/
theorem Rp.of_lap {b : R.Sm} {p : ℂ → ℂ} (hm : MemLp p 2 (R.spec f)) (h0 : p 0 = 0)
    (h : R.Rp f (Lap b).1 fun k => -((‖k‖ ^ 2 : ℝ) : ℂ) * p k) : R.Rp f b.1 p := by
  have m1 : ∀ v, MemLp (fun k => dsym v k * p k) 2 (R.spec f) := fun v => by
    refine MemLp.of_le_mul (c := ‖v‖) (hm.norm.add h.mem.norm)
      ((dsym_continuous v).aestronglyMeasurable.mul hm.aestronglyMeasurable) (Eventually.of_forall fun k => ?_)
    simp only [Pi.add_apply]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    have e1 := dsym_norm_le v k
    have e2 : ‖k‖ ≤ 1 + ‖k‖ ^ 2 := by nlinarith [sq_nonneg (‖k‖ - 1)]
    calc _ ≤ ‖v‖ * ‖k‖ * ‖p k‖ := mul_le_mul_of_nonneg_right e1 (norm_nonneg _)
      _ ≤ ‖v‖ * (1 + ‖k‖ ^ 2) * ‖p k‖ := by gcongr
      _ = _ := by ring
  have m2 : ∀ v, MemLp (fun k => dsym v k * (dsym v k * p k)) 2 (R.spec f) := fun v => by
    refine MemLp.of_le_mul (c := ‖v‖ ^ 2) h.mem ((dsym_continuous v).aestronglyMeasurable.mul (m1 v).aestronglyMeasurable)
      (Eventually.of_forall fun k => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have e1 := dsym_norm_le v k
    calc _ ≤ (‖v‖ * ‖k‖) * (‖v‖ * ‖k‖) := mul_le_mul e1 e1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have d1 : ∀ v, R.HasD v (b.1 - R.sp f p) (R.D v b.1 - R.sp f fun k => dsym v k * p k) :=
    fun v => (hasD_of_smooth b.2 v).sub (hasD_sp R hm (m1 v))
  have d2 : ∀ v, R.HasD v (R.D v b.1 - R.sp f fun k => dsym v k * p k) (R.D v (R.D v b.1) - R.sp f fun k => dsym v k * (dsym v k * p k)) :=
    fun v => (hasD_of_smooth (b.2.D v) v).sub (hasD_sp R (m1 v) (m2 v))
  have a0 : R.atom 0 (Lap b).1 = 0 := by
    change R.atom 0 (R.D 1 (R.D 1 b.1) + R.D I (R.D I b.1)) = 0
    rw [atom_add, atom_D (b.2.D 1), atom_D (b.2.D I), add_zero]
  have h3 := h.eq
  rw [a0, sub_zero] at h3
  have key := invariant_of_harmonic (d1 1) (d1 I) (d2 1) (d2 I) (by
    have e : R.D 1 (R.D 1 b.1) + R.D I (R.D I b.1) = R.sp f fun k => dsym 1 k * (dsym 1 k * p k) + dsym I k * (dsym I k * p k) := by
      change (Lap b).1 = _
      rw [h3]; congr 1; funext k; rw [← dsym_sq_add]; ring
    rw [R.sp_add (m2 1) (m2 I)] at e
    rw [sub_add_sub_comm, e, sub_self])
  obtain ⟨m3, e3⟩ := atom_zero_sp hm
  have e4 : R.atom 0 (R.sp f p) = 0 := by
    rw [e3]
    have : (fun k => ind0 k * p k) = fun _ => (0:ℂ) * 1 := by
      funext k
      by_cases hk : k = 0
      · rw [hk, h0]; simp
      · rw [ind0_ne hk]; simp
    rw [this, R.sp_smul (memLp_const 1), zero_smul]
  refine ⟨hm, h0, ?_⟩
  have e5 := R.atom_eq_self key
  rw [atom_sub, e4, sub_zero] at e5
  rw [e5]; abel

end Rep

/-! ### The recursion -/
open Rep

/-- `(k·y)(l·y)` as a function of `s = k + l`, for unit vectors `k, l` -/
noncomputable def pp (y s : ℂ) : ℂ := ((‖y‖ ^ 2 / 4 * ‖s‖ ^ 2 - ⟪s, I * y⟫_ℝ ^ 2 / ‖s‖ ^ 2 : ℝ) : ℂ)

/-- the multiplier of `(∂ᵧⁿ f) f` -/
noncomputable def qn (y : ℂ) : ℕ → ℂ → ℂ
  | 0 => fun s => 1 - ind0 s
  | 1 => fun s => 1 / 2 * (dsym y s * (1 - ind0 s))
  | n + 2 => fun s => dsym y s * qn y (n + 1) s + pp y s * qn y n s

lemma qn_zero (y : ℂ) : ∀ n, qn y n 0 = 0
  | 0 => by simp [qn, ind0_zero]
  | 1 => by simp [qn, ind0_zero]
  | n + 2 => by change dsym y 0 * qn y (n + 1) 0 + pp y 0 * qn y n 0 = 0; rw [qn_zero y (n + 1), qn_zero y n]; simp

lemma inner_sq_le (s y : ℂ) : ⟪s, I * y⟫_ℝ ^ 2 ≤ ‖s‖ ^ 2 * ‖y‖ ^ 2 := by
  have h := abs_real_inner_le_norm s (I * y)
  rw [norm_mul, norm_I, one_mul] at h
  rw [← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

lemma pp_norm_le (y s : ℂ) : ‖pp y s‖ ≤ ‖y‖ ^ 2 * (1 + ‖s‖ ^ 2) := by
  rw [pp, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : ⟪s, I * y⟫_ℝ ^ 2 / ‖s‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    by_cases hs : ‖s‖ = 0
    · rw [hs]; simp
    · rw [div_le_iff₀ (by positivity)]; exact (inner_sq_le s y).trans_eq (mul_comm _ _)
  have h2 : 0 ≤ ⟪s, I * y⟫_ℝ ^ 2 / ‖s‖ ^ 2 := by positivity
  have h3 : 0 ≤ ‖y‖ ^ 2 * ‖s‖ ^ 2 := by positivity
  constructor <;> nlinarith

lemma pp_measurable (y : ℂ) : Measurable (pp y) := by unfold pp; fun_prop

lemma pp_mul_sq {s : ℂ} (hs : s ≠ 0) (y : ℂ) : ((‖s‖ ^ 2 : ℝ) : ℂ) * pp y s
    = ((‖y‖ ^ 2 / 4 : ℝ) : ℂ) * ((‖s‖ ^ 2 : ℝ) : ℂ) ^ 2 + dsym (I * y) s ^ 2 := by
  have h : ((‖s‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs
    exact_mod_cast pow_ne_zero 2 this
  rw [pp, dsym, mul_pow, I_sq]; push_cast at h ⊢; field_simp; ring

section field
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- iterated derivatives in the space of fields on the circle -/
noncomputable def Dg (y : ℂ) (f : (R4 P).He) : ℕ → (R4 P).He
  | 0 => f
  | n + 1 => (R4 P).Dh y (Dg y f n)

lemma Dg_coe (y : ℂ) (f : (R4 P).He) (n : ℕ) : (Dg y f n).1 = Dn y f.1 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Dn, ← ih]; rfl

theorem rp_qn (y : ℂ) (f : (R4 P).He) : ∀ n, (R2 P).Rp (mul4 P f.1 f.1) (Mh P (Dg y f n) f).1 (qn y n)
  | 0 => Rp.self
  | 1 => by
    have h1 : (Mh P (Dg y f 1) f) = (1 / 2 : ℂ) • (R2 P).Ds y (Mh P f f) := by
      rw [Ds_Mh, Mh_comm f]; change Mh P ((R4 P).Dh y f) f = _; module
    rw [h1]
    exact (((Rp.self (R := R2 P) (f := mul4 P f.1 f.1)).D (Mh P f f).2 y).smul (1 / 2))
  | n + 2 => by
    have ih0 := rp_qn y f n
    have ih1 := rp_qn y f (n + 1)
    -- the difference
    set b : (R2 P).Sm := Mh P (Dg y f (n + 1)) ((R4 P).Dh y f) with hb
    have e1 : Mh P (Dg y f (n + 2)) f = (R2 P).Ds y (Mh P (Dg y f (n + 1)) f) - b := by
      rw [Ds_Mh, add_sub_cancel_right]; rfl
    have h2 : (R2 P).Rp (mul4 P f.1 f.1) (Lap b).1 fun s => -((‖s‖ ^ 2 : ℝ) : ℂ) * (-(pp y s * qn y n s)) := by
      have e2 : Lap b = ((‖y‖ ^ 2 / 4 : ℝ) : ℂ) • Lap (Lap (Mh P (Dg y f n) f))
          + (R2 P).Ds (I * y) ((R2 P).Ds (I * y) (Mh P (Dg y f n) f)) := circle_identity y (Dg y f n) f
      rw [e2]
      refine ((ih0.lap.lap.smul ((‖y‖ ^ 2 / 4 : ℝ) : ℂ)).add ((ih0.D (Mh P (Dg y f n) f).2 (I * y)).D
        ((Mh P (Dg y f n) f).2.D (I * y)) (I * y))).congr fun s => ?_
      by_cases hs : s = 0
      · rw [hs, qn_zero]; simp
      · linear_combination (-qn y n s) * pp_mul_sq hs y
    have m1 : MemLp (fun s => -(pp y s * qn y n s)) 2 ((R2 P).spec (mul4 P f.1 f.1)) := by
      refine MemLp.of_le_mul (c := ‖y‖ ^ 2) (ih0.mem.norm.add ih0.lap.mem.norm)
        ((pp_measurable y).aestronglyMeasurable.mul ih0.mem.aestronglyMeasurable).neg (Eventually.of_forall fun s => ?_)
      simp only [Pi.add_apply]
      rw [norm_neg, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (by positivity)]
      calc _ ≤ ‖y‖ ^ 2 * (1 + ‖s‖ ^ 2) * ‖qn y n s‖ := mul_le_mul_of_nonneg_right (pp_norm_le y s) (norm_nonneg _)
        _ = _ := by ring
    have h3 := Rp.of_lap m1 (by rw [qn_zero]; simp) h2
    rw [e1]
    exact ((ih1.D (Mh P (Dg y f (n + 1)) f).2 y).sub h3).congr fun s => by rw [qn]; ring

end field

/-! ### Closed form -/

/-- a square root of `4 - |s|²` -/
noncomputable def th (s : ℂ) : ℂ := if ‖s‖ ≤ 2 then (√(4 - ‖s‖ ^ 2) : ℝ) else I * (√(‖s‖ ^ 2 - 4) : ℝ)

lemma th_sq (s : ℂ) : th s ^ 2 = 4 - ((‖s‖ ^ 2 : ℝ) : ℂ) := by
  unfold th
  have h0 := norm_nonneg s
  split_ifs with h
  · rw [← ofReal_pow, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  · rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by nlinarith)]; push_cast; ring

/-- the phase -/
noncomputable def bet (y s : ℂ) : ℂ := th s * ((⟪s, I * y⟫_ℝ / ‖s‖ : ℝ) : ℂ)

lemma bet_smul (t : ℝ) (y s : ℂ) : bet ((t : ℂ) * y) s = t * bet y s := by
  have : I * ((t : ℂ) * y) = t • (I * y) := by rw [Complex.real_smul]; ring
  rw [bet, bet, this, inner_smul_right]; push_cast; ring

lemma inner_sq_add (s y : ℂ) : ⟪s, y⟫_ℝ ^ 2 + ⟪s, I * y⟫_ℝ ^ 2 = ‖s‖ ^ 2 * ‖y‖ ^ 2 := by
  have h9 : ∀ k : ℂ, ‖k‖ ^ 2 = k.re ^ 2 + k.im ^ 2 := fun k => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h9, h9]; simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im, I_re, I_im]; ring

lemma bet_rel {s : ℂ} (hs : s ≠ 0) (y : ℂ) : dsym y s ^ 2 + 4 * pp y s = -bet y s ^ 2 := by
  have h : (‖s‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hs
  have h1 : ((⟪s, y⟫_ℝ : ℝ) : ℂ) ^ 2 + ((⟪s, I * y⟫_ℝ : ℝ) : ℂ) ^ 2 = (‖s‖ : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2 := by
    exact_mod_cast inner_sq_add s y
  rw [bet, mul_pow, th_sq, dsym, pp, mul_pow, I_sq]
  push_cast
  field_simp
  linear_combination (-(‖s‖ : ℂ) ^ 2) * h1

lemma qn_closed {s : ℂ} (hs : s ≠ 0) (y : ℂ) : ∀ n, qn y n s
    = 1 / 2 * ((1 / 2 * (dsym y s + I * bet y s)) ^ n + (1 / 2 * (dsym y s - I * bet y s)) ^ n)
  | 0 => by change 1 - ind0 s = _; rw [ind0_ne hs]; norm_num
  | 1 => by change 1 / 2 * (dsym y s * (1 - ind0 s)) = _; rw [ind0_ne hs]; ring
  | n + 2 => by
    change dsym y s * qn y (n + 1) s + pp y s * qn y n s = _
    rw [qn_closed hs y n, qn_closed hs y (n + 1)]
    have h := bet_rel hs y
    have h1 : (1 / 2 * (dsym y s + I * bet y s)) ^ 2 = dsym y s * (1 / 2 * (dsym y s + I * bet y s)) + pp y s := by
      linear_combination (-1 / 4) * h + (bet y s ^ 2 / 4) * I_sq
    have h2 : (1 / 2 * (dsym y s - I * bet y s)) ^ 2 = dsym y s * (1 / 2 * (dsym y s - I * bet y s)) + pp y s := by
      linear_combination (-1 / 4) * h + (bet y s ^ 2 / 4) * I_sq
    rw [pow_add _ n 2, pow_add _ n 2, h1, h2]; ring

/-- the multiplier of `(U_{-y} f)(U_y f)` -/
noncomputable def cb (y s : ℂ) : ℂ := (1 - ind0 s) * Complex.cos (bet y s)

section field2
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- the multiplier of `(U_y f) f` -/
noncomputable def cw (y s : ℂ) : ℂ := (1 - ind0 s) * (ex ((1 / 2 : ℝ) • y) s * Complex.cos (bet y s / 2))

lemma rp_w (y : ℂ) (f : (R4 P).He) : (R2 P).Rp (mul4 P f.1 f.1) (mul4 P ((R4 P).U y f.1) f.1) (cw y) := by
  have h1 := ((mul4 P).flip f.1).hasSum (taylor f.2 y)
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (Mh P (Dg y f n) f).1) (mul4 P ((R4 P).U y f.1) f.1) := by
    refine h1.congr_fun fun n => ?_
    rw [Mh_coe, Dg_coe]; simp
  have h3 := h2.tendsto_sum_nat
  have h4 : Tendsto (fun N => ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • (Mh P (Dg y f n) f).1
      - (R2 P).atom 0 (∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • (Mh P (Dg y f n) f).1)) atTop
      (𝓝 (mul4 P ((R4 P).U y f.1) f.1 - (R2 P).atom 0 (mul4 P ((R4 P).U y f.1) f.1))) :=
    h3.sub (((((R2 P).eig 0).starProjection).continuous.tendsto _).comp h3)
  have hr : ∀ N, (R2 P).Rp (mul4 P f.1 f.1) (∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • (Mh P (Dg y f n) f).1)
      fun s => ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * qn y n s := by
    intro N
    induction N with
    | zero =>
      have := (rp_qn y f 0).smul 0
      simpa using this
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add ((rp_qn y f N).smul _)
  simp only [fun N => (hr N).eq] at h4
  obtain ⟨m, e⟩ := (R2 P).sp_lim (m := cw y) (fun N => (hr N).mem) h4 (Eventually.of_forall fun s => by
    by_cases hs : s = 0
    · subst hs
      simp only [qn_zero, mul_zero, Finset.sum_const_zero, cw, ind0_zero, sub_self, zero_mul]
      exact tendsto_const_nhds
    · have k1 := (NormedSpace.expSeries_div_hasSum_exp (1 / 2 * (dsym y s + I * bet y s)))
      have k2 := (NormedSpace.expSeries_div_hasSum_exp (1 / 2 * (dsym y s - I * bet y s)))
      have k3 := ((k1.add k2).mul_left (1 / 2)).tendsto_sum_nat
      rw [← Complex.exp_eq_exp_ℂ] at k3
      have e1 : cw y s = 1 / 2 * (cexp (1 / 2 * (dsym y s + I * bet y s)) + cexp (1 / 2 * (dsym y s - I * bet y s))) := by
        rw [cw, ind0_ne hs, sub_zero, one_mul, Complex.cos, ex, inner_smul_right, mul_div_assoc', mul_add,
          ← Complex.exp_add, ← Complex.exp_add, dsym, add_div]
        have a1 : ((1 / 2 * ⟪s, y⟫_ℝ : ℝ) : ℂ) * I + bet y s / 2 * I = 1 / 2 * ((⟪s, y⟫_ℝ : ℂ) * I + I * bet y s) := by
          push_cast; ring
        have a2 : ((1 / 2 * ⟪s, y⟫_ℝ : ℝ) : ℂ) * I + -(bet y s / 2) * I = 1 / 2 * ((⟪s, y⟫_ℝ : ℂ) * I - I * bet y s) := by
          push_cast; ring
        rw [a1, a2]; ring
      rw [e1]
      refine k3.congr fun N => Finset.sum_congr rfl fun n _ => ?_
      rw [qn_closed hs]; ring)
  exact ⟨m, by simp [cw, ind0_zero], e⟩

lemma U_atom_zero {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X) (x : ℂ) (b : X) :
    R.U x (R.atom 0 b) = R.atom 0 b ∧ R.atom 0 (R.U x b) = R.atom 0 b := by
  have h : ∀ x : ℂ, ∀ e ∈ R.eig 0, R.U x e = e := fun x e he => by
    have := he x; rwa [chr_zero_left, map_one, one_smul] at this
  refine ⟨h x _ (R.atom_mem 0 b), ?_⟩
  refine R.atom_eq_of (R.atom_mem 0 b) fun e he => ?_
  rw [inner_eig R he, chr_zero_left, map_one, one_mul]
  have h2 : R.atom 0 b - b ∈ (R.eig 0)ᗮ := by
    rw [← neg_sub]; exact Submodule.neg_mem _ (Submodule.sub_starProjection_mem_orthogonal b)
  have h3 := (Submodule.mem_orthogonal _ _).1 h2 e he
  rw [inner_sub_right, sub_eq_zero] at h3
  exact h3.symm

/-- **The fibre formula**: `(U_{-y} f)(U_y f)` is `cos β_y (D) f²` up to its mean. -/
theorem rp_W (y : ℂ) (f : (R4 P).He) : (R2 P).Rp (mul4 P f.1 f.1) (prodw (-1) f.1 f.1 y) (cb y) := by
  have h := rp_w ((2:ℝ) * y) f
  have e1 : prodw (-1) f.1 f.1 y = (R2 P).U (-y) (mul4 P ((R4 P).U ((2:ℝ) * y) f.1) f.1) := by
    rw [mul4_equiv, ← (R4 P).add', mul4_comm, prodw]
    congr 4 <;> (push_cast; ring)
  have e2 : (R2 P).U (-y) ((R2 P).sp (mul4 P f.1 f.1) (cw ((2:ℝ) * y))) = (R2 P).sp (mul4 P f.1 f.1) (cb y) := by
    rw [(R2 P).U_sp h.mem]
    congr 1; funext s
    have a1 : ((1 / 2 : ℝ)) • (((2:ℝ) : ℂ) * y) = y := by rw [Complex.real_smul]; push_cast; ring
    rw [cw, cb, a1, bet_smul, ex_neg]
    have a2 : (starRingEnd ℂ) (ex y s) * ex y s = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ex_norm]; simp
    have a3 : ((2:ℝ) : ℂ) * bet y s / 2 = bet y s := by push_cast; ring
    rw [a3]
    linear_combination ((1 - ind0 s) * Complex.cos (bet y s)) * a2
  have m := (R2 P).ex_mul_memLp (-y) h.mem
  refine ⟨m.ae_eq (Eventually.of_forall fun s => ?_), by simp [cb, ind0_zero], ?_⟩
  · have a1 : ((1 / 2 : ℝ)) • (((2:ℝ) : ℂ) * y) = y := by rw [Complex.real_smul]; push_cast; ring
    rw [cw, cb, a1, bet_smul, ex_neg]
    have a2 : (starRingEnd ℂ) (ex y s) * ex y s = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ex_norm]; simp
    have a3 : ((2:ℝ) : ℂ) * bet y s / 2 = bet y s := by push_cast; ring
    rw [a3]
    linear_combination ((1 - ind0 s) * Complex.cos (bet y s)) * a2
  · rw [e1, (U_atom_zero _ _ _).2, ← e2, ← h.eq, map_sub, (U_atom_zero _ _ _).1]

end field2
end Dodecagonal
