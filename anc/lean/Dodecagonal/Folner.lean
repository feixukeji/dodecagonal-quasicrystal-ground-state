import Dodecagonal.Amplitude

/-! # Fejér-type kernels from finite sets with small boundary

For a finite set `S` of frequencies there are finite sets `F` of frequencies which are almost
invariant under translation by `S`; the kernels `|∑_{x∈F} e^{ix·y}|²/|F|` are nonnegative, have mean
one, and their coefficients at `S` are close to one. -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

section combinatorial
open Classical

/-- sums `∑ m_j j`, `0 ≤ m_j < n` -/
noncomputable def box (S : Finset ℂ) (n : ℕ) : Finset ℂ :=
  (Fintype.piFinset fun _ : S => Finset.range n).image fun m => ∑ j : S, (m j : ℂ) * j.1

lemma mem_box {S : Finset ℂ} {n : ℕ} {x : ℂ} :
    x ∈ box S n ↔ ∃ m : S → ℕ, (∀ j, m j < n) ∧ ∑ j : S, (m j : ℂ) * j.1 = x := by
  simp [box, Fintype.mem_piFinset]

lemma box_card_le (S : Finset ℂ) (n : ℕ) : (box S n).card ≤ n ^ S.card := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]; simp

lemma box_mono (S : Finset ℂ) (n : ℕ) : box S n ⊆ box S (n + 1) := by
  intro x hx
  rw [mem_box] at *
  obtain ⟨m, h1, h2⟩ := hx
  exact ⟨m, fun j => (h1 j).trans (Nat.lt_succ_self n), h2⟩

lemma box_add {S : Finset ℂ} {n : ℕ} {k x : ℂ} (hk : k ∈ S) (hx : x ∈ box S n) : x + k ∈ box S (n + 1) := by
  rw [mem_box] at *
  obtain ⟨m, h1, h2⟩ := hx
  refine ⟨fun j => m j + if j = ⟨k, hk⟩ then 1 else 0, fun j => ?_, ?_⟩
  · have := h1 j; dsimp only; split_ifs <;> omega
  · push_cast
    simp only [add_mul, Finset.sum_add_distrib, h2]
    simp

lemma box_nonempty (S : Finset ℂ) {n : ℕ} (hn : 0 < n) : (box S n).Nonempty :=
  ⟨0, mem_box.2 ⟨fun _ => 0, fun _ => hn, by simp⟩⟩

lemma exists_box (S : Finset ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, 0 < n ∧ ((box S (n + 1)).card : ℝ) ≤ (1 + ε) * (box S n).card := by
  by_contra! h
  have h1 : ∀ n : ℕ, (1 + ε) ^ n ≤ (box S (n + 1)).card := by
    intro n
    induction n with
    | zero =>
      have := (box_nonempty S (n := 0 + 1) (by norm_num)).card_pos
      simpa using this
    | succ n ih =>
      have h2 := h (n + 1) (Nat.succ_pos n)
      calc (1 + ε) ^ (n + 1) = (1 + ε) * (1 + ε) ^ n := by ring
        _ ≤ (1 + ε) * (box S (n + 1)).card := by gcongr
        _ ≤ _ := h2.le
  have h2 := tendsto_pow_const_div_const_pow_of_one_lt S.card (r := 1 + ε) (by linarith)
  have h3 : ∀ᶠ n : ℕ in atTop, ((n:ℝ) ^ S.card) / (1 + ε) ^ n < 1 / (1 + ε) :=
    h2.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h3
  have h4 := hN (N + 1) (Nat.le_succ N)
  have h5 : ((1 + ε) ^ N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ S.card := (h1 N).trans (by exact_mod_cast box_card_le S (N+1))
  rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_succ] at h4
  nlinarith

/-- the coefficients of the kernel -/
noncomputable def coef (F : Finset ℂ) (k : ℂ) : ℝ := (F.filter fun x => x + k ∈ F).card / F.card

lemma coef_nonneg (F : Finset ℂ) (k : ℂ) : 0 ≤ coef F k := by unfold coef; positivity

lemma coef_le (F : Finset ℂ) (k : ℂ) : coef F k ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)

lemma coef_neg (F : Finset ℂ) (k : ℂ) : coef F (-k) = coef F k := by
  unfold coef
  congr 2
  refine Finset.card_bij' (fun x _ => x + -k) (fun x _ => x + k) ?_ ?_ ?_ ?_ <;> intro x hx <;>
    simp only [Finset.mem_filter] at hx ⊢ <;> (try ring) <;>
    exact ⟨hx.2, by simpa using hx.1⟩

lemma coef_count (F : Finset ℂ) (k : ℂ) :
    ∑ x ∈ F, ∑ x' ∈ F, (if k = x - x' then (1:ℝ) else 0) = F.card * coef F k := by
  by_cases h0 : F.card = 0
  · rw [Finset.card_eq_zero] at h0; simp [h0]
  have h0' : (F.card : ℝ) ≠ 0 := by exact_mod_cast h0
  unfold coef
  rw [mul_div_cancel₀ _ h0', Finset.sum_comm, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x' _ => ?_
  have : ∀ x, k = x - x' ↔ x' + k = x := fun x => by
    constructor
    · intro h; rw [h]; ring
    · intro h; rw [← h]; ring
  simp only [this]
  rw [Finset.sum_ite_eq]

/-- Følner sets. -/
theorem exists_folner (S : Finset ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℂ, F.Nonempty ∧ ∀ k ∈ S, 1 - ε ≤ coef F k := by
  obtain ⟨n, hn, h⟩ := exists_box S hε
  refine ⟨box S n, box_nonempty S hn, fun k hk => ?_⟩
  set F := box S n with hF
  have hpos : (0:ℝ) < F.card := by exact_mod_cast (box_nonempty S hn).card_pos
  unfold coef
  rw [le_div_iff₀ hpos]
  -- the complement injects into the boundary
  have h1 : (F.filter fun x => x + k ∉ F).card + F.card ≤ (box S (n + 1)).card := by
    have h2 : ((F.filter fun x => x + k ∉ F).image (· + k)).card = (F.filter fun x => x + k ∉ F).card :=
      Finset.card_image_of_injective _ (add_left_injective k)
    rw [← h2, ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset ?_ (box_mono S n))
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact box_add hk (Finset.mem_filter.1 hx).1
    · rw [Finset.disjoint_left]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_filter.1 hx).2
  have h3 := Finset.card_filter_add_card_filter_not (s := F) (fun x => x + k ∈ F)
  have h1' : ((F.filter fun x => x + k ∉ F).card : ℝ) + F.card ≤ (box S (n + 1)).card := by exact_mod_cast h1
  have h3' : ((F.filter fun x => x + k ∈ F).card : ℝ) + (F.filter fun x => x + k ∉ F).card = F.card := by
    exact_mod_cast h3
  linarith

/-- the kernel -/
noncomputable def kern (F : Finset ℂ) (y : ℂ) : ℂ := (F.card : ℂ)⁻¹ * ∑ x ∈ F, ∑ x' ∈ F, chr (x - x') y

lemma kern_continuous (F : Finset ℂ) : Continuous (kern F) := by
  unfold kern
  exact continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun x' _ => chr_continuous _)

lemma kern_eq (F : Finset ℂ) (y : ℂ) : kern F y = (((F.card : ℝ)⁻¹ * ‖∑ x ∈ F, chr x y‖ ^ 2 : ℝ) : ℂ) := by
  have : ((‖∑ x ∈ F, chr x y‖ ^ 2 : ℝ) : ℂ) = ∑ x ∈ F, ∑ x' ∈ F, chr (x - x') y := by
    rw [ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [sub_eq_add_neg, chr_add_left, chr_neg_left]
  rw [kern, ofReal_mul, this]; push_cast; rfl

lemma kern_norm (F : Finset ℂ) (y : ℂ) : (‖kern F y‖ : ℂ) = kern F y := by
  rw [kern_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma kern_integrable (F : Finset ℂ) (ν : Measure ℂ) [IsFiniteMeasure ν] : Integrable (kern F) ν := by
  unfold kern
  exact (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun x' _ => chr_integrable ν _).const_mul _

/-- averages of the kernel tend to one -/
lemma kern_mean {F : Finset ℂ} (hF : F.Nonempty) :
    Tendsto (fun r : ℝ => ∫ y, ‖kern F y‖ ∂(gam r)) atTop (𝓝 1) := by
  have e1 : ∀ r : ℝ, ((∫ y, ‖kern F y‖ ∂(gam r) : ℝ) : ℂ)
      = (F.card : ℂ)⁻¹ * ∑ x ∈ F, ∑ x' ∈ F, ((Real.exp (-(r ^ 2 * ‖x - x'‖ ^ 2 / 2)) : ℝ) : ℂ) := by
    intro r
    rw [← integral_complex_ofReal]
    simp only [kern_norm]
    unfold kern
    rw [integral_const_mul, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun x' _ => chr_integrable _ _]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun x' _ => chr_integrable _ _]
    refine Finset.sum_congr rfl fun x' _ => ?_
    have := ft_gam_chr r (x - x') 0
    simp only [Rep.ft, inner_zero_left, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, zero_sub, norm_neg] at this
    exact this
  have e2 : ∀ r : ℝ, ∫ y, ‖kern F y‖ ∂(gam r)
      = (F.card : ℝ)⁻¹ * ∑ x ∈ F, ∑ x' ∈ F, Real.exp (-(r ^ 2 * ‖x - x'‖ ^ 2 / 2)) := by
    intro r; apply Complex.ofReal_injective; rw [e1]; push_cast; rfl
  simp only [e2]
  have h : Tendsto (fun r : ℝ => (F.card : ℝ)⁻¹ * ∑ x ∈ F, ∑ x' ∈ F, Real.exp (-(r ^ 2 * ‖x - x'‖ ^ 2 / 2))) atTop
      (𝓝 ((F.card : ℝ)⁻¹ * ∑ x ∈ F, ∑ x' ∈ F, if ‖x - x'‖ = 0 then 1 else 0)) :=
    (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun x' _ => Rep.tendsto_exp_neg _).const_mul _
  convert h using 2
  have : ∑ x ∈ F, ∑ x' ∈ F, (if ‖x - x'‖ = 0 then (1:ℝ) else 0) = F.card := by
    simp only [norm_eq_zero, sub_eq_zero]
    rw [Finset.sum_congr rfl fun x hx => by rw [Finset.sum_ite_eq, if_pos hx]]
    simp
  rw [this]
  exact (inv_mul_cancel₀ (by exact_mod_cast hF.card_pos.ne')).symm

end combinatorial
end Dodecagonal
