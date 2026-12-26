import Dodecagonal.Paper81Data
import Dodecagonal.Cont
import Dodecagonal.Paper81Raw

/-! # `Σ_t ≥ 0`: the Hilbert space part of Theorem 8.1 (a) -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Matrix
open scoped InnerProductSpace ENNReal

namespace Rep
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}
variable {f g o : X} {s t : Set ℂ} {a b : ℂ → ℝ}

lemma con_univ : R.Con f univ := Eventually.of_forall fun _ => mem_univ _
lemma rs_eigen (ho : R.Con o {0}) (a : ℂ → ℝ) : R.rs o a = ((a 0 : ℝ) : ℂ) • o := by
  rw [← ho.rs_congr (a := fun _ => a 0) (b := a) (memLp_const _) (fun k hk => by rw [mem_singleton_iff.1 hk])]
  have h := R.sp_smul (f := o) (m := fun _ => 1) (memLp_const 1) ((a 0 : ℝ) : ℂ)
  rw [R.sp_one] at h
  rw [← h]; simp [rs]
lemma rs_adj (ha : Bmr a) (f g : X) : ⟪f, R.rs g a⟫_ℂ = ⟪R.rs f a, g⟫_ℂ := by
  have h1 : Bmr fun _ => (1 : ℝ) := ⟨measurable_const, 1, fun _ => by simp⟩
  have h := R.rs_inner ha h1 f g
  rw [rs_one] at h
  rw [h]; simp only [mul_one]
lemma rs_symm_re (ha : Bmr a) (f g : X) : (⟪f, R.rs g a⟫_ℂ).re = (⟪g, R.rs f a⟫_ℂ).re := by
  rw [rs_adj ha]; exact inner_re_symm (𝕜 := ℂ) _ _

lemma matpos3 {S : ℂ → Fin 3 → Fin 3 → ℝ} (hb : ∀ i j, Bmr fun k => S k i j) (hs : ∀ k i j, S k i j = S k j i) (h : ∀ k (y : Fin 3 → ℝ), 0 ≤ ∑ i, ∑ j, y i * S k i j * y j) (B : Fin 3 → X) :
    0 ≤ ∑ i, ∑ j, (⟪B i, R.rs (B j) (fun k => S k i j)⟫_ℂ).re := by
  have h1 := R.matpos (hb 0 0) (hb 1 1) (hb 2 2) (hb 0 1).1 (hb 0 2).1 (hb 1 2).1 (fun k x y z => by
    have := h k ![x, y, z]
    simp only [Fin.sum_univ_three] at this
    rw [hs k 1 0, hs k 2 0, hs k 2 1] at this
    refine this.trans_eq (by simp; ring)) (B 0) (B 1) (B 2)
  have e : ∀ i j, (⟪B j, R.rs (B i) (fun k => S k j i)⟫_ℂ).re = (⟪B i, R.rs (B j) (fun k => S k i j)⟫_ℂ).re := fun i j => by
    rw [rs_symm_re (hb j i)]; simp only [fun k => hs k j i]
  refine h1.trans_eq ?_
  simp only [Fin.sum_univ_three]
  rw [e 0 1, e 0 2, e 1 2]
  have h2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  simp only [add_re, h2]; ring

lemma form2 {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosSemidef) (z : Fin 2 → X) : 0 ≤ ∑ i, ∑ j, K i j * (⟪z i, z j⟫_ℂ).re := by
  have hs : K 1 0 = K 0 1 := by have := hK.1.apply 0 1; simpa using this
  have hp : ∀ x y : ℝ, 0 ≤ K 0 0 * x ^ 2 + 2 * K 0 1 * (x * y) + K 1 1 * y ^ 2 := fun x y => by
    have h := (posSemidef_iff_dotProduct_mulVec.1 hK).2 ![x, y]
    simp [mulVec, dotProduct, Fin.sum_univ_two, hs] at h
    linarith
  have h1 : ∀ i, (⟪z i, z i⟫_ℂ).re = ‖z i‖ ^ 2 := fun i => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h3 : (⟪z 1, z 0⟫_ℂ).re = (⟪z 0, z 1⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  have h4 := abs_le.1 ((Complex.abs_re_le_norm (⟪z 0, z 1⟫_ℂ)).trans (norm_inner_le_norm _ _))
  simp only [Fin.sum_univ_two, h1, h3, hs]
  have k1 := hp ‖z 0‖ ‖z 1‖
  have k2 := hp ‖z 0‖ (-‖z 1‖)
  rcases le_total 0 (K 0 1) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h4.1 h]
  · nlinarith [mul_le_mul_of_nonpos_left h4.2 h]
end Rep

namespace P81
open Rep

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X)

/-- `h(-Δ) u` -/
noncomputable def mult (h : ℝ → ℝ) (u : X) : X := R.rs u fun k => h (‖k‖ ^ 2)

/-- `G̃(τ) = G(τ) - χ₀(τ)² K(τ)` -/
noncomputable def Gt (D : Data) (χ₀ : ℝ → ℝ) (τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := D.G τ - χ₀ τ ^ 2 • D.K3 τ

/-- **the right-hand side of (8.1)** in terms of `ψ₁, ψ_q, B, J, Z` -/
noncomputable def SigV (D : Data) (t : ℝ) (χ₀ : ℝ → ℝ) (X1 Xq : ℝ → Fin 3 → ℝ) (u v : X) (B : Fin 3 → X) (J : X) (Z : ℕ → Fin 2 → X) : ℝ :=
  3384 * t - 96 + 2 * (D.b₁ * ‖u‖ ^ 2 + D.b_q * ‖v‖ ^ 2)
  + (D.g₀1 t * ‖u‖ ^ 2 + 2 * ∑ i, (⟪u, mult R (fun τ => X1 τ i) (B i)⟫_ℂ).re)
  + (D.g₀q t * ‖v‖ ^ 2 + 2 * ∑ i, (⟪v, mult R (fun τ => Xq τ i) (B i)⟫_ℂ).re)
  + ∑ i, ∑ j, (⟪B i, mult R (fun τ => Gt D χ₀ τ i j) (B j)⟫_ℂ).re
  + 4 * (⟪J, mult R (fun τ => D.δ.eval τ) J⟫_ℂ).re
  + ∑ n ∈ D.evn, ∑ i, ∑ j, D.Kn n i j * (⟪Z n i, Z n j⟫_ℂ).re

/-- the shells `A_ρ` -/
def Ash (ρ η : ℝ) : Set ℂ := {k | |‖k‖ - ρ| ≤ η}
/-- the ranges of the three components -/
def Scp : Fin 3 → Set ℂ := ![{k | ‖k‖ ^ 2 ≤ 4.001}, {k | ‖k‖ ^ 2 ≤ 4 * q ^ 2 + 0.001}, {k | (q - 1) ^ 2 - 0.001 ≤ ‖k‖ ^ 2 ∧ ‖k‖ ^ 2 ≤ (q + 1) ^ 2 + 0.001}]
def Bal : Set ℂ := {k | ‖k‖ ^ 2 ≤ 16}

lemma mAsh (ρ η : ℝ) : MeasurableSet (Ash ρ η) := (isClosed_le (continuous_norm.sub continuous_const).abs continuous_const).measurableSet
lemma mBal : MeasurableSet Bal := (isClosed_le nsq_cont continuous_const).measurableSet
lemma mScp (i : Fin 3) : MeasurableSet (Scp i) := by
  fin_cases i
  · exact (isClosed_le nsq_cont continuous_const).measurableSet
  · exact (isClosed_le nsq_cont continuous_const).measurableSet
  · exact ((isClosed_le continuous_const nsq_cont).inter (isClosed_le nsq_cont continuous_const)).measurableSet
lemma q_num : 1.9318 < q ∧ q < 1.9319 ∧ 3.73 < q ^ 2 ∧ q ^ 2 < 3.7321 := by
  have h1 := rr_bds
  have h2 := q2r
  have h3 := q_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [h1.1, h1.2]
lemma Scp_bal (i : Fin 3) : Scp i ⊆ Bal := by
  obtain ⟨h1, h2, h3, h4⟩ := q_num
  fin_cases i
  · intro k (hk : ‖k‖ ^ 2 ≤ 4.001); show ‖k‖ ^ 2 ≤ 16; linarith
  · intro k (hk : ‖k‖ ^ 2 ≤ 4 * q ^ 2 + 0.001); show ‖k‖ ^ 2 ≤ 16; linarith
  · intro k hk; have := hk.2; show ‖k‖ ^ 2 ≤ 16; nlinarith

/-- functions of `|k|²`, cut off -/
noncomputable def bd (h : ℝ → ℝ) : ℂ → ℝ := Bal.indicator fun k => h (‖k‖ ^ 2)
/-- measurable functions that are bounded on `[0,16]` -/
def Lb (h : ℝ → ℝ) : Prop := Measurable h ∧ ∃ C, ∀ τ, 0 ≤ τ → τ ≤ 16 → |h τ| ≤ C
lemma Lb.of_cont {h : ℝ → ℝ} (hc : Continuous h) : Lb h := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 16)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨hc.measurable, B, fun τ h0 h1 => hB τ ⟨h0, h1⟩⟩
lemma Lb.bmr {h : ℝ → ℝ} (hh : Lb h) : Bmr (bd h) := by
  obtain ⟨hm, C, hC⟩ := hh
  refine ⟨(hm.comp nsq_cont.measurable).indicator mBal, |C|, fun k => ?_⟩
  by_cases hk : k ∈ Bal
  · rw [bd, indicator_of_mem hk]; exact (hC _ (sq_nonneg _) hk).trans (le_abs_self _)
  · rw [bd, indicator_of_notMem hk, abs_zero]; exact abs_nonneg _
variable {R}
lemma mult_bd {h : ℝ → ℝ} (hh : Lb h) {f : X} {s : Set ℂ} (hf : R.Con f s) (hs : s ⊆ Bal) : mult R h f = R.rs f (bd h) :=
  (hf.rs_congr (hh.bmr.bmu.memLp _) fun k hk => by rw [bd, indicator_of_mem (hs hk)]).symm
lemma bmr_ind {a : ℂ → ℝ} (h : Bmr a) {s : Set ℂ} (hs : MeasurableSet s) : Bmr (s.indicator a) := by
  obtain ⟨hm, C, hC⟩ := h
  refine ⟨hm.indicator hs, |C|, fun k => ?_⟩
  by_cases hk : k ∈ s
  · rw [indicator_of_mem hk]; exact (hC k).trans (le_abs_self _)
  · rw [indicator_of_notMem hk, abs_zero]; exact abs_nonneg _
lemma mask' {f g : X} {s t : Set ℂ} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : R.Con f s) (h' : R.Con g t) {a : ℂ → ℝ} (ha : Bmr a) : ⟪f, R.rs g a⟫_ℂ = ⟪f, R.rs g ((s ∩ t).indicator a)⟫_ℂ :=
  h.mask hs ht h' (ha.bmu.memLp _) (bmr_ind ha ht)
lemma Lb.mul {h h' : ℝ → ℝ} (a : Lb h) (b : Lb h') : Lb fun τ => h τ * h' τ := by
  obtain ⟨m1, C, hC⟩ := a
  obtain ⟨m2, C', hC'⟩ := b
  refine ⟨m1.mul m2, |C| * |C'|, fun τ h0 h1 => ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hC τ h0 h1).trans (le_abs_self _)) ((hC' τ h0 h1).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
lemma rs_smul' {a : ℂ → ℝ} (ha : Bmr a) (c : ℝ) (f : X) : R.rs f (fun k => c * a k) = (c : ℂ) • R.rs f a := by
  have h := R.sp_smul (f := f) (ha.bmu.memLp _) (c : ℂ)
  rw [rs, rs, ← h]; congr 1; funext k; push_cast; rfl
lemma bmr_smul {a : ℂ → ℝ} (ha : Bmr a) (c : ℝ) : Bmr fun k => c * a k := by
  obtain ⟨hm, C, hC⟩ := ha
  exact ⟨hm.const_mul c, |c| * C, fun k => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC k) (abs_nonneg _)⟩
lemma bmr_add {a b : ℂ → ℝ} (ha : Bmr a) (hb : Bmr b) : Bmr fun k => a k + b k := by
  obtain ⟨hm, C, hC⟩ := ha
  obtain ⟨hm', C', hC'⟩ := hb
  exact ⟨hm.add hm', C + C', fun k => (abs_add_le _ _).trans (add_le_add (hC k) (hC' k))⟩
lemma rs_comb {a b c : ℂ → ℝ} (ha : Bmr a) (hb : Bmr b) (hc : Bmr c) (x y : ℝ) (f : X) :
    R.rs f (fun k => a k + x * b k + y * c k) = R.rs f a + (x : ℂ) • R.rs f b + (y : ℂ) • R.rs f c := by
  rw [R.rs_add (bmr_add ha (bmr_smul hb x)) (bmr_smul hc y), R.rs_add ha (bmr_smul hb x), rs_smul' hb, rs_smul' hc]

/-- completing the square on one shell -/
lemma sq_part {A : Set ℂ} (hA : MeasurableSet A) {u : X} (hu : R.Con u A) {x : ℝ → Fin 3 → ℝ} (hx : ∀ i, Lb fun τ => x τ i) (B : Fin 3 → X) {g₀ : ℝ} (hg : 0 < g₀) :
    0 ≤ g₀ * ‖u‖ ^ 2 + 2 * ∑ i, (⟪u, R.rs (B i) (bd fun τ => x τ i)⟫_ℂ).re + 1 / g₀ * ∑ i, ∑ j, (⟪B i, R.rs (B j) (A.indicator (bd fun τ => x τ i * x τ j))⟫_ℂ).re := by
  have hb : ∀ i, Bmr (A.indicator (bd fun τ => x τ i)) := fun i => bmr_ind (hx i).bmr hA
  set y : X := ∑ i, R.rs (B i) (A.indicator (bd fun τ => x τ i)) with hy
  have h1 : ∑ i, (⟪u, R.rs (B i) (bd fun τ => x τ i)⟫_ℂ).re = (⟪u, y⟫_ℂ).re := by
    rw [hy, inner_sum, re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mask' hA MeasurableSet.univ hu con_univ (hx i).bmr, inter_univ]
  have h2 : ∑ i, ∑ j, (⟪B i, R.rs (B j) (A.indicator (bd fun τ => x τ i * x τ j))⟫_ℂ).re = ‖y‖ ^ 2 := by
    have : ‖y‖ ^ 2 = (⟪y, y⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [this, hy, sum_inner, re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [R.rs_inner (hb i) (hb j)]
    congr 3; funext k
    by_cases hk : k ∈ A
    · simp only [indicator_of_mem hk]
      by_cases hk' : k ∈ Bal
      · simp only [bd, indicator_of_mem hk']
      · simp only [bd, indicator_of_notMem hk', mul_zero]
    · simp only [indicator_of_notMem hk, mul_zero]
  have h3 : ‖((g₀ : ℝ) : ℂ) • u + y‖ ^ 2 = g₀ ^ 2 * ‖u‖ ^ 2 + 2 * (g₀ * (⟪u, y⟫_ℂ).re) + ‖y‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) (((g₀ : ℝ) : ℂ) • u) y
    rw [this, norm_smul, inner_smul_left, conj_ofReal, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    congr 3
    exact re_ofReal_mul _ _
  rw [h1, h2]
  have h4 := mul_nonneg (one_div_pos.2 hg).le (sq_nonneg ‖((g₀ : ℝ) : ℂ) • u + y‖)
  rw [h3] at h4
  refine h4.trans_eq ?_
  field_simp

/-- what `Σ_t` needs to know about `ψ₁, ψ_q, B, J`; `o` is the constant function `1` -/
structure Vec (R : Rep X) (η : ℝ) (u v : X) (B : Fin 3 → X) (J o : X) : Prop where
  hu : R.Con u (Ash 1 η)
  hv : R.Con v (Ash q η)
  hB : ∀ i, R.Con (B i) (Scp i)
  hJ : R.Con J (Scp 2)
  ho : R.Con o {0}
  no : ‖o‖ = 1
  e0 : ⟪o, B 0⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ)
  e1 : ⟪o, B 1⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ)

/-- the cut-off `χ₀` of the paper -/
structure Chi (χ₀ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ sminf χ₀
  nonneg : ∀ τ, 0 ≤ τ → 0 ≤ χ₀ τ
  le_one : ∀ τ, 0 ≤ τ → χ₀ τ ≤ 1
  one : ∀ τ, 0 ≤ τ → τ ≤ 1 / 40 → χ₀ τ = 1
  zero : ∀ τ, 1 / 20 ≤ τ → χ₀ τ = 0

section pos
variable {D : Data} {t η : ℝ} {χ₀ : ℝ → ℝ} {X1 Xq : ℝ → Fin 3 → ℝ}

lemma zero_Scp2 : (0 : ℂ) ∉ Scp 2 := fun h => by
  have h1 : (q - 1) ^ 2 - 0.001 ≤ ‖(0 : ℂ)‖ ^ 2 := h.1
  obtain ⟨h2, h3, _, _⟩ := q_num
  rw [norm_zero] at h1; nlinarith
lemma Ash_sq {ρ η : ℝ} {k : ℂ} (h : k ∈ Ash ρ η) (hη : η ≤ 1 / 100000) (h0 : 0.9 ≤ ρ) (h1 : ρ ≤ 2) : |‖k‖ ^ 2 - ρ ^ 2| ≤ 5 * η ∧ 0.8 ≤ ‖k‖ ^ 2 := by
  have h2 := abs_le.1 (show |‖k‖ - ρ| ≤ η from h)
  have h3 : ‖k‖ ^ 2 - ρ ^ 2 = (‖k‖ - ρ) * (‖k‖ + ρ) := by ring
  constructor
  · rw [h3, abs_mul]
    have : |‖k‖ + ρ| ≤ 5 := by rw [abs_le]; constructor <;> linarith
    have := mul_le_mul (show |‖k‖ - ρ| ≤ η from h) this (abs_nonneg _) ((abs_nonneg _).trans (show |‖k‖ - ρ| ≤ η from h))
    linarith
  · nlinarith [h2.1]

lemma psd3 {M : Matrix (Fin 3) (Fin 3) ℝ} (y : Fin 3 → ℝ) : y ⬝ᵥ (M *ᵥ y) = ∑ i, ∑ j, y i * M i j * y j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- the pointwise positivity of the symbol -/
lemma symb_pos (hc : D.Cond t) (hχ : Chi χ₀) (hη : η ≤ 1 / 100000) (g1 : 0 < D.g₀1 t) (gq : 0 < D.g₀q t)
    (hX1 : ∀ k ∈ Ash 1 η, (blk (D.g₀1 t) (X1 (‖k‖ ^ 2)) (D.G (‖k‖ ^ 2))).PosSemidef) (hXq : ∀ k ∈ Ash q η, (blk (D.g₀q t) (Xq (‖k‖ ^ 2)) (D.G (‖k‖ ^ 2))).PosSemidef)
    (k : ℂ) (y : Fin 3 → ℝ) (hy : ∀ i, y i ≠ 0 → k ∈ Scp i) :
    0 ≤ y ⬝ᵥ (Gt D χ₀ (‖k‖ ^ 2) *ᵥ y) - 1 / D.g₀1 t * (Ash 1 η).indicator (fun k => (X1 (‖k‖ ^ 2) ⬝ᵥ y) ^ 2) k - 1 / D.g₀q t * (Ash q η).indicator (fun k => (Xq (‖k‖ ^ 2) ⬝ᵥ y) ^ 2) k := by
  obtain ⟨q1, q2, q3, q4⟩ := q_num
  have hτ : 0 ≤ ‖k‖ ^ 2 := sq_nonneg _
  have e : y ⬝ᵥ (Gt D χ₀ (‖k‖ ^ 2) *ᵥ y) = y ⬝ᵥ (D.G (‖k‖ ^ 2) *ᵥ y) - χ₀ (‖k‖ ^ 2) ^ 2 * (y ⬝ᵥ (D.K3 (‖k‖ ^ 2) *ᵥ y)) := by
    rw [Gt, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have key : ∀ {g₀ : ℝ} (hg : 0 < g₀) {x : Fin 3 → ℝ} (_ : (blk g₀ x (D.G (‖k‖ ^ 2))).PosSemidef), 0 ≤ y ⬝ᵥ (D.G (‖k‖ ^ 2) *ᵥ y) - 1 / g₀ * (x ⬝ᵥ y) ^ 2 := by
    intro g₀ hg x h
    have := (posSemidef_iff_dotProduct_mulVec.1 h).2 (Sum.elim (fun _ => -(x ⬝ᵥ y) / g₀) y)
    rw [star_trivial, blk_form] at this
    refine this.trans_eq ?_
    field_simp; ring
  by_cases h1 : k ∈ Ash 1 η
  · have hk := Ash_sq h1 hη (by norm_num) (by norm_num)
    have h2 : k ∉ Ash q η := fun h2 => by
      have a1 := abs_le.1 (show |‖k‖ - 1| ≤ η from h1)
      have a2 := abs_le.1 (show |‖k‖ - q| ≤ η from h2)
      linarith
    rw [indicator_of_mem h1, indicator_of_notMem h2, e, hχ.zero _ (by linarith)]
    have := key g1 (hX1 k h1)
    refine this.trans_eq (by ring)
  · by_cases h2 : k ∈ Ash q η
    · have hk := Ash_sq h2 hη (by linarith) (by linarith)
      rw [indicator_of_notMem h1, indicator_of_mem h2, e, hχ.zero _ (by linarith)]
      have := key gq (hXq k h2)
      refine this.trans_eq (by ring)
    · rw [indicator_of_notMem h1, indicator_of_notMem h2, mul_zero, mul_zero, sub_zero, sub_zero, e]
      have p1 := hc.P1 _ hτ y (fun h => hy 0 h) (fun h => hy 1 h) (fun h => hy 2 h)
      by_cases h3 : ‖k‖ ^ 2 ≤ 1 / 20
      · have y2 : y 2 = 0 := by
          by_contra h
          have := (hy 2 h).1
          nlinarith
        have p2 := (posSemidef_iff_dotProduct_mulVec.1 (hc.P2 _ hτ h3)).2 ![y 0, y 1]
        have e2 : star ![y 0, y 1] ⬝ᵥ ((Matrix.of fun i j : Fin 2 => D.G (‖k‖ ^ 2) i.castSucc j.castSucc - D.K (‖k‖ ^ 2) i j) *ᵥ ![y 0, y 1])
            = y ⬝ᵥ (D.G (‖k‖ ^ 2) *ᵥ y) - y ⬝ᵥ (D.K3 (‖k‖ ^ 2) *ᵥ y) := by
          rw [psd3, psd3, star_trivial]
          simp only [Fin.sum_univ_three, y2, Data.K3]
          simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [e2] at p2
        have c0 := hχ.nonneg _ hτ
        have c1 := hχ.le_one _ hτ
        have c2 : χ₀ (‖k‖ ^ 2) ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 c2) p1, mul_nonneg (sq_nonneg (χ₀ (‖k‖ ^ 2))) p2]
      · rw [hχ.zero _ (by linarith)]
        refine p1.trans_eq (by ring)
end pos
end P81
end Dodecagonal
