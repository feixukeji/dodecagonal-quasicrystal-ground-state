import Dodecagonal.Paper81Data

/-! # Convex combinations of data -/

namespace Dodecagonal
open Polynomial Matrix

namespace P81
namespace Data

/-- the kernel vector -/
def v0 : Fin 3 → ℝ := ![2, 2, 4]

lemma ker_of {g₀ : ℝ} {x : Fin 3 → ℝ} {G : Matrix (Fin 3) (Fin 3) ℝ} (hs : G.IsSymm) (hp : ∀ y, y ≠ 0 → 0 < y ⬝ᵥ (G *ᵥ y)) {v : Fin 3 → ℝ} (hx : x = -(G *ᵥ v)) (hg : g₀ = v ⬝ᵥ (G *ᵥ v)) (hv : v ≠ 0) :
    (blk g₀ x G).PosSemidef ∧ LinearMap.ker (Matrix.toLin' (blk g₀ x G)) = Submodule.span ℝ {Sum.elim (fun _ => 1) v} := by
  have sy : ∀ y z : Fin 3 → ℝ, y ⬝ᵥ (G *ᵥ z) = z ⬝ᵥ (G *ᵥ y) := fun y z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  have key : ∀ (s : ℝ) (y : Fin 3 → ℝ), g₀ * s ^ 2 + 2 * s * (x ⬝ᵥ y) + y ⬝ᵥ (G *ᵥ y) = (y - s • v) ⬝ᵥ (G *ᵥ (y - s • v)) := fun s y => by
    rw [hx, hg, neg_dotProduct, dotProduct_comm (G *ᵥ v) y, mulVec_sub, mulVec_smul]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [sy v y]; ring
  have nn : ∀ y, 0 ≤ y ⬝ᵥ (G *ᵥ y) := fun y => by
    by_cases h : y = 0
    · rw [h]; simp
    · exact (hp y h).le
  have psd : (blk g₀ x G).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
    · rw [blk, IsHermitian, fromBlocks_conjTranspose]
      congr 1
      all_goals first | (ext i j; simp) | exact hs
    · rw [star_trivial, sum_eta w, blk_form, key]; exact nn _
  refine ⟨psd, le_antisymm (fun w hw => ?_) ?_⟩
  · rw [LinearMap.mem_ker, toLin'_apply] at hw
    have h1 : w ⬝ᵥ (blk g₀ x G *ᵥ w) = 0 := by rw [hw, dotProduct_zero]
    rw [sum_eta w, blk_form, key] at h1
    set y := fun j => w (Sum.inr j)
    set s := w (Sum.inl ())
    have h2 : y - s • v = 0 := by by_contra h; exact absurd h1 (hp _ h).ne'
    refine Submodule.mem_span_singleton.2 ⟨s, ?_⟩
    rw [sum_eta w]
    funext i
    rcases i with ⟨⟩ | j
    · simp [s]
    · have := congrFun (sub_eq_zero.1 h2) j
      simpa using this.symm
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, toLin'_apply, blk_mulVec, hx, hg, neg_dotProduct, dotProduct_comm (G *ᵥ v) v]
    funext i; rcases i with ⟨⟩ | j <;> simp

/-- the conditions in the form that is preserved by convex combinations -/
structure Good (D : Data) (t : ℝ) : Prop where
  N_pos : 0 < D.N
  hC_def : ∀ τ a b : ℂ, a ^ 2 = 1 - τ / 4 → b ^ 2 = (q : ℂ) ^ 2 - τ / 4 → aeval τ D.hC = 3 * t - aeval ((a + b) ^ 2) D.hD - aeval ((b - a) ^ 2) D.hD
  I1 : ∀ k₁ k₂ k₃ k₄ : ℂ, ‖k₁‖ = 1 → ‖k₂‖ = 1 → ‖k₃‖ = 1 → ‖k₄‖ = q → k₁ + k₂ + k₃ + k₄ = 0 →
    D.hA.eval (‖k₁ + k₂‖ ^ 2) + D.hA.eval (‖k₁ + k₃‖ ^ 2) + D.hA.eval (‖k₂ + k₃‖ ^ 2) = 3 * t
  I2 : ∀ k₁ k₂ k₃ k₄ : ℂ, ‖k₁‖ = q → ‖k₂‖ = q → ‖k₃‖ = q → ‖k₄‖ = 1 → k₁ + k₂ + k₃ + k₄ = 0 →
    D.hB.eval (‖k₁ + k₂‖ ^ 2) + D.hB.eval (‖k₁ + k₃‖ ^ 2) + D.hB.eval (‖k₂ + k₃‖ ^ 2) = 3 * t
  I3 : D.g11.eval 4 + 2 * D.g11.eval 0 = 3 * t
  I3' : D.gqq.eval (4 * q ^ 2) + 2 * D.gqq.eval 0 = 3 * t
  dl : ∃ d : ℝ[X], D.g1q - D.hD = C 2 * w * d ∧ ∀ τ, (q - 1) ^ 2 - 0.001 ≤ τ → τ ≤ (q + 1) ^ 2 + 0.001 → 0 ≤ d.eval τ
  P1 : ∀ τ, 0 ≤ τ → ∀ v : Fin 3 → ℝ, (v 0 ≠ 0 → τ ≤ 4.001) → (v 1 ≠ 0 → τ ≤ 4 * q ^ 2 + 0.001) → (v 2 ≠ 0 → (q - 1) ^ 2 - 0.001 ≤ τ ∧ τ ≤ (q + 1) ^ 2 + 0.001) →
    0 ≤ v ⬝ᵥ (D.G τ *ᵥ v)
  P2 : ∀ τ, 0 ≤ τ → τ ≤ 1 / 20 → ∀ y : Fin 2 → ℝ, 0 ≤ y ⬝ᵥ ((Matrix.of fun i j : Fin 2 => D.G τ i.castSucc j.castSucc - D.K τ i j) *ᵥ y)
  P3 : ∀ n ∈ D.evn, ∀ y : Fin 2 → ℝ, 0 ≤ y ⬝ᵥ (D.Kn n *ᵥ y)
  P3' : ∀ y : Fin 3 → ℝ, 0 ≤ y ⬝ᵥ (D.Y t *ᵥ y)
  pd1 : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ (D.G 1 *ᵥ y)
  pdq : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ (D.G (q ^ 2) *ᵥ y)
  x1e : D.x1 = -(D.G 1 *ᵥ v0)
  xqe : D.xq = -(D.G (q ^ 2) *ᵥ v0)
  g1e : D.g₀1 t = v0 ⬝ᵥ (D.G 1 *ᵥ v0)
  gqe : D.g₀q t = v0 ⬝ᵥ (D.G (q ^ 2) *ᵥ v0)

lemma G_symm (D : Data) (τ : ℝ) : (D.G τ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma Kn_symm (D : Data) (n : ℕ) : (D.Kn n).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma K_symm (D : Data) (τ : ℝ) : (D.K τ).IsSymm := by
  ext i j
  simp only [transpose_apply, K, of_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← (Kn_symm D n).apply]; ring
lemma Y_symm (D : Data) (t : ℝ) : (D.Y t).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma w_ne : w ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval (1 + q ^ 2)) h
  simp only [w, eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_self, eval_zero] at this
  have := q_pos
  nlinarith
lemma psd_of {n : Type} [Fintype n] {M : Matrix n n ℝ} (hs : M.IsSymm) (h : ∀ y, 0 ≤ y ⬝ᵥ (M *ᵥ y)) : M.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hs) fun w => by rw [star_trivial]; exact h w

theorem Good.cond {D : Data} {t : ℝ} (h : D.Good t) : D.Cond t := by
  obtain ⟨d, hd, hd2⟩ := h.dl
  have e : D.δ = d := by rw [δ, hd]; exact mul_div_cancel_left₀ _ (mul_ne_zero (by simp) w_ne)
  have hv : v0 ≠ 0 := fun h => by have := congrFun h 0; simp [v0] at this
  have k1 := ker_of (G_symm D 1) h.pd1 h.x1e h.g1e hv
  have kq := ker_of (G_symm D (q ^ 2)) h.pdq h.xqe h.gqe hv
  have hw : ∀ s : ℝ, s ^ 2 = 1 → w.eval ((q + s) ^ 2) = 0 := fun s hs => by
    simp only [w, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    have : (q + s) ^ 2 - (1 + q ^ 2) = 2 * q * s := by linear_combination hs
    rw [this]; linear_combination (-q ^ 2) * hs
  have i4 : ∀ s : ℝ, s ^ 2 = 1 → D.g1q.eval ((q + s) ^ 2) = D.hD.eval ((q + s) ^ 2) := fun s hs => by
    have := congrArg (Polynomial.eval ((q + s) ^ 2)) hd
    rw [eval_sub, eval_mul, eval_mul, hw s hs, mul_zero, zero_mul] at this; linarith
  exact { N_pos := h.N_pos, hC_def := h.hC_def, I1 := h.I1, I2 := h.I2, I3 := ⟨h.I3, h.I3'⟩, I4 := ⟨i4 1 (by norm_num), by have := i4 (-1) (by norm_num); rwa [← sub_eq_add_neg] at this⟩
          P1 := h.P1, P1' := by rw [e]; exact hd2
          P2 := fun τ h0 h1 => psd_of (by
            ext i j
            simp only [transpose_apply, of_apply]
            rw [(G_symm D τ).apply, (K_symm D τ).apply]) (h.P2 τ h0 h1)
          P3 := fun n hn => psd_of (Kn_symm D n) (h.P3 n hn), P3' := psd_of (Y_symm D t) h.P3', P4 := ⟨k1.1, v0, k1.2⟩, P4' := ⟨kq.1, v0, kq.2⟩ }

/-- the interpolation -/
noncomputable def mix (θ : ℝ) (D D' : Data) : Data where
  hA := C (1 - θ) * D.hA + C θ * D'.hA
  hB := C (1 - θ) * D.hB + C θ * D'.hB
  hC := C (1 - θ) * D.hC + C θ * D'.hC
  hD := C (1 - θ) * D.hD + C θ * D'.hD
  N := D.N
  c11 n := (1 - θ) * D.c11 n + θ * D'.c11 n
  cqq n := (1 - θ) * D.cqq n + θ * D'.cqq n
  c1q n := (1 - θ) * D.c1q n + θ * D'.c1q n
  β := (1 - θ) * D.β + θ * D'.β
  γ := (1 - θ) * D.γ + θ * D'.γ
  b₁ := (1 - θ) * D.b₁ + θ * D'.b₁
  b_q := (1 - θ) * D.b_q + θ * D'.b_q

section
variable (θ : ℝ) {D D' : Data} (hN : D'.N = D.N)
include hN
lemma mix_g11 : (mix θ D D').g11 = C (1 - θ) * D.g11 + C θ * D'.g11 := by
  simp only [g11, mix, hN, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by simp only [C_add, C_mul]; ring
lemma mix_gqq : (mix θ D D').gqq = C (1 - θ) * D.gqq + C θ * D'.gqq := by
  simp only [gqq, mix, hN, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by simp only [C_add, C_mul]; ring
lemma mix_g1q : (mix θ D D').g1q = C (1 - θ) * D.g1q + C θ * D'.g1q := by
  simp only [g1q, mix, hN, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by simp only [C_add, C_mul]; ring
lemma mix_G (τ : ℝ) : (mix θ D D').G τ = (1 - θ) • D.G τ + θ • D'.G τ := by
  have a1 : (mix θ D D').hA = C (1 - θ) * D.hA + C θ * D'.hA := rfl
  have a2 : (mix θ D D').hB = C (1 - θ) * D.hB + C θ * D'.hB := rfl
  have a3 : (mix θ D D').hC = C (1 - θ) * D.hC + C θ * D'.hC := rfl
  have a4 : (mix θ D D').hD = C (1 - θ) * D.hD + C θ * D'.hD := rfl
  ext i j
  rw [G, mix_g11 θ hN, mix_gqq θ hN, mix_g1q θ hN, a1, a2, a3, a4]
  simp only [eval_add, eval_mul, eval_C]
  fin_cases i <;> fin_cases j <;> simp [G] <;> ring
lemma mix_Kn (n : ℕ) : (mix θ D D').Kn n = (1 - θ) • D.Kn n + θ • D'.Kn n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Kn, mix] <;> ring
lemma mix_K (τ : ℝ) : (mix θ D D').K τ = (1 - θ) • D.K τ + θ • D'.K τ := by
  ext i j
  have e : D'.evn = D.evn := by rw [evn, evn, hN]
  have e' : (mix θ D D').evn = D.evn := rfl
  simp only [K, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e, e', Finset.mul_sum, ← Finset.sum_add_distrib, mix_Kn θ hN]
  exact Finset.sum_congr rfl fun n _ => by ring
lemma mix_Y (t t' : ℝ) : (mix θ D D').Y ((1 - θ) * t + θ * t') = (1 - θ) • D.Y t + θ • D'.Y t' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Y, H, mix] <;> ring

lemma form_mix {n : Type} [Fintype n] {M M' : Matrix n n ℝ} (y : n → ℝ) : y ⬝ᵥ (((1 - θ) • M + θ • M') *ᵥ y) = (1 - θ) * (y ⬝ᵥ (M *ᵥ y)) + θ * (y ⬝ᵥ (M' *ᵥ y)) := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]; rfl

theorem Good.mix {t t' : ℝ} (h : D.Good t) (h' : D'.Good t') (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : (mix θ D D').Good ((1 - θ) * t + θ * t') := by
  have h2 : 0 ≤ 1 - θ := by linarith
  have nn : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ (1 - θ) * a + θ * b := fun ha hb => add_nonneg (mul_nonneg h2 ha) (mul_nonneg h0 hb)
  have pp : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - θ) * a + θ * b := fun {a b} ha hb => by
    rcases eq_or_lt_of_le h0 with h3 | h3
    · subst h3; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h2 ha.le) (mul_pos h3 hb)
  have fm := fun {n : Type} [Fintype n] (M M' : Matrix n n ℝ) (y : n → ℝ) => form_mix (M := M) (M' := M') θ hN y
  constructor
  · exact h.N_pos
  · intro τ a b ha hb
    have e1 := h.hC_def τ a b ha hb
    have e2 := h'.hC_def τ a b ha hb
    simp only [Data.mix, map_add, map_mul, aeval_C, Complex.coe_algebraMap]
    push_cast
    rw [e1, e2]; ring
  · intro k₁ k₂ k₃ k₄ a1 a2 a3 a4 a5
    have e1 := h.I1 k₁ k₂ k₃ k₄ a1 a2 a3 a4 a5
    have e2 := h'.I1 k₁ k₂ k₃ k₄ a1 a2 a3 a4 a5
    simp only [Data.mix, eval_add, eval_mul, eval_C]
    linear_combination (1 - θ) * e1 + θ * e2
  · intro k₁ k₂ k₃ k₄ a1 a2 a3 a4 a5
    have e1 := h.I2 k₁ k₂ k₃ k₄ a1 a2 a3 a4 a5
    have e2 := h'.I2 k₁ k₂ k₃ k₄ a1 a2 a3 a4 a5
    simp only [Data.mix, eval_add, eval_mul, eval_C]
    linear_combination (1 - θ) * e1 + θ * e2
  · rw [mix_g11 θ hN]; simp only [eval_add, eval_mul, eval_C]; linear_combination (1 - θ) * h.I3 + θ * h'.I3
  · rw [mix_gqq θ hN]; simp only [eval_add, eval_mul, eval_C]; linear_combination (1 - θ) * h.I3' + θ * h'.I3'
  · obtain ⟨d, e1, p1⟩ := h.dl
    obtain ⟨d', e2, p2⟩ := h'.dl
    refine ⟨C (1 - θ) * d + C θ * d', ?_, fun τ a1 a2 => ?_⟩
    · rw [mix_g1q θ hN]; simp only [Data.mix]; linear_combination C (1 - θ) * e1 + C θ * e2
    · simp only [eval_add, eval_mul, eval_C]; exact nn (p1 τ a1 a2) (p2 τ a1 a2)
  · intro τ a0 v a1 a2 a3
    rw [mix_G θ hN, fm]; exact nn (h.P1 τ a0 v a1 a2 a3) (h'.P1 τ a0 v a1 a2 a3)
  · intro τ a0 a1 y
    have e : (Matrix.of fun i j : Fin 2 => (Data.mix θ D D').G τ i.castSucc j.castSucc - (Data.mix θ D D').K τ i j)
        = (1 - θ) • (Matrix.of fun i j : Fin 2 => D.G τ i.castSucc j.castSucc - D.K τ i j) + θ • (Matrix.of fun i j : Fin 2 => D'.G τ i.castSucc j.castSucc - D'.K τ i j) := by
      ext i j
      simp only [of_apply, mix_G θ hN, mix_K θ hN, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [e, fm]; exact nn (h.P2 τ a0 a1 y) (h'.P2 τ a0 a1 y)
  · intro n hn y
    have e : D'.evn = D.evn := by rw [evn, evn, hN]
    rw [mix_Kn θ hN, fm]; exact nn (h.P3 n hn y) (h'.P3 n (by rw [e]; exact hn) y)
  · intro y; rw [mix_Y θ hN, fm]; exact nn (h.P3' y) (h'.P3' y)
  · intro y hy; rw [mix_G θ hN, fm]; exact pp (h.pd1 y hy) (h'.pd1 y hy)
  · intro y hy; rw [mix_G θ hN, fm]; exact pp (h.pdq y hy) (h'.pdq y hy)
  · have e : (Data.mix θ D D').x1 = (1 - θ) • D.x1 + θ • D'.x1 := by
      ext i; fin_cases i <;> simp [x1, Data.mix] <;> ring
    rw [e, h.x1e, h'.x1e, mix_G θ hN, add_mulVec, smul_mulVec, smul_mulVec]; module
  · have e : (Data.mix θ D D').xq = (1 - θ) • D.xq + θ • D'.xq := by
      ext i; fin_cases i <;> simp [xq, Data.mix] <;> ring
    rw [e, h.xqe, h'.xqe, mix_G θ hN, add_mulVec, smul_mulVec, smul_mulVec]; module
  · rw [mix_G θ hN, fm, ← h.g1e, ← h'.g1e]; simp only [g₀1, Data.mix]; ring
  · rw [mix_G θ hN, fm, ← h.gqe, ← h'.gqe]; simp only [g₀q, Data.mix]; ring
end

end Data
end P81
end Dodecagonal
