import Dodecagonal.Paper81Pos

/-! # `Σ_t ≥ 0` for abstract vectors -/

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set Matrix
open scoped InnerProductSpace ENNReal
open Rep

namespace P81
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {R : Rep X}
variable {D : Data} {t η : ℝ} {χ₀ : ℝ → ℝ} {X1 Xq : ℝ → Fin 3 → ℝ}

lemma G_symm' (τ : ℝ) (i j : Fin 3) : D.G τ i j = D.G τ j i := by
  fin_cases i <;> fin_cases j <;> rfl
lemma K3_symm (τ : ℝ) (i j : Fin 3) : D.K3 τ i j = D.K3 τ j i := by
  have h : D.K τ 0 1 = D.K τ 1 0 := by
    simp only [Data.K, of_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Data.Kn]; simp; ring
  fin_cases i <;> fin_cases j <;> first | rfl | exact h | exact h.symm
lemma Gt_symm (τ : ℝ) (i j : Fin 3) : Gt D χ₀ τ i j = Gt D χ₀ τ j i := by
  simp only [Gt, Matrix.sub_apply, Matrix.smul_apply, G_symm' τ i j, K3_symm τ i j]
lemma lb_G (i j : Fin 3) : Lb fun τ => D.G τ i j := by
  refine Lb.of_cont ?_
  have h : ∀ F : Polynomial ℝ, Continuous fun τ : ℝ => F.eval τ := fun F => F.continuous
  fin_cases i <;> fin_cases j <;> first | exact h _ | exact continuous_const.mul ((h _).add (h _))
lemma lb_K3 (i j : Fin 3) : Lb fun τ => D.K3 τ i j := by
  refine Lb.of_cont ?_
  have h : ∀ i j, Continuous fun τ : ℝ => D.K τ i j := fun i j => by
    simp only [Data.K, of_apply]
    fun_prop
  fin_cases i <;> fin_cases j <;> first | exact h _ _ | exact continuous_const
lemma Lb.sub {h h' : ℝ → ℝ} (a : Lb h) (b : Lb h') : Lb fun τ => h τ - h' τ := by
  obtain ⟨m1, C, hC⟩ := a
  obtain ⟨m2, C', hC'⟩ := b
  exact ⟨m1.sub m2, C + C', fun τ h0 h1 => (abs_sub _ _).trans (add_le_add (hC τ h0 h1) (hC' τ h0 h1))⟩
lemma Chi.lb (h : Chi χ₀) : Lb χ₀ := ⟨h.smooth.continuous.measurable, 1, fun τ h0 _ => by rw [abs_of_nonneg (h.nonneg τ h0)]; exact h.le_one τ h0⟩
lemma lb_Gt (hχ : Chi χ₀) (i j : Fin 3) : Lb fun τ => Gt D χ₀ τ i j := by
  have h := (lb_G (D := D) i j).sub ((hχ.lb.mul hχ.lb).mul (lb_K3 (D := D) i j))
  refine ⟨?_, ?_⟩
  · have e : (fun τ => Gt D χ₀ τ i j) = fun τ => D.G τ i j - χ₀ τ * χ₀ τ * D.K3 τ i j := by funext τ; simp only [Gt, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq]
    rw [e]; exact h.1
  · obtain ⟨C, hC⟩ := h.2
    refine ⟨C, fun τ h0 h1 => ?_⟩
    have := hC τ h0 h1
    simpa only [Gt, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq] using this

/-- the off-diagonal parts of the shift `B = B' + M·1` vanish -/
lemma shift_form {o : X} (ho : R.Con o {0}) (no : ‖o‖ = 1) {B : Fin 3 → X} {M : Fin 3 → ℝ} (h0 : ∀ i, ⟪o, B i⟫_ℂ = ((M i : ℝ) : ℂ)) {g : ℂ → Fin 3 → Fin 3 → ℝ} (hg : ∀ i j, Bmr fun k => g k i j) :
    ∑ i, ∑ j, (⟪B i, R.rs (B j) (fun k => g k i j)⟫_ℂ).re = ∑ i, ∑ j, (⟪B i - ((M i : ℝ) : ℂ) • o, R.rs (B j - ((M j : ℝ) : ℂ) • o) (fun k => g k i j)⟫_ℂ).re + ∑ i, ∑ j, M i * M j * g 0 i j := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have oo : ⟪o, o⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, no]; norm_num
  have h1 : R.rs (B j - ((M j : ℝ) : ℂ) • o) (fun k => g k i j) = R.rs (B j) (fun k => g k i j) - ((M j : ℝ) : ℂ) • ((g 0 i j : ℝ) : ℂ) • o := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, R.rs_vadd (hg i j), R.rs_vsmul (hg i j), R.rs_vsmul (hg i j), rs_eigen ho, neg_one_smul, ← sub_eq_add_neg]
  have h2 : ⟪o, R.rs (B j) (fun k => g k i j)⟫_ℂ = ((g 0 i j * M j : ℝ) : ℂ) := by
    rw [rs_adj (hg i j), rs_eigen ho, inner_smul_left, conj_ofReal, h0]; push_cast; ring
  have h3 : ⟪B i, o⟫_ℂ = ((M i : ℝ) : ℂ) := by rw [← inner_conj_symm, h0, conj_ofReal]
  rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, h2, h3, oo, conj_ofReal]
  have : ∀ z : ℂ, (z - ((M j : ℝ) : ℂ) * (((g 0 i j : ℝ) : ℂ) * ((M i : ℝ) : ℂ)) - (((M i : ℝ) : ℂ) * ((g 0 i j * M j : ℝ) : ℂ) - ((M i : ℝ) : ℂ) * (((M j : ℝ) : ℂ) * (((g 0 i j : ℝ) : ℂ) * 1)))) = z + ((-(M i * M j * g 0 i j) : ℝ) : ℂ) := fun z => by
    push_cast; ring
  rw [this, add_re, ofReal_re]; ring

theorem SigV_nonneg (hc : D.Cond t) (hχ : Chi χ₀) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 100000) (g1 : 0 < D.g₀1 t) (gq : 0 < D.g₀q t)
    (c1 : ∀ i, Lb fun τ => X1 τ i) (cq : ∀ i, Lb fun τ => Xq τ i)
    (hX1 : ∀ k ∈ Ash 1 η, (blk (D.g₀1 t) (X1 (‖k‖ ^ 2)) (D.G (‖k‖ ^ 2))).PosSemidef) (hXq : ∀ k ∈ Ash q η, (blk (D.g₀q t) (Xq (‖k‖ ^ 2)) (D.G (‖k‖ ^ 2))).PosSemidef)
    {u v J o : X} {B : Fin 3 → X} (n : Vec R η u v B J o) (Z : ℕ → Fin 2 → X) : 0 ≤ SigV R D t χ₀ X1 Xq u v B J Z := by
  obtain ⟨q1, q2, q3, q4⟩ := q_num
  set M : Fin 3 → ℝ := ![‖u‖ ^ 2, ‖v‖ ^ 2, 0] with hM
  have h0 : ∀ i, ⟪o, B i⟫_ℂ = ((M i : ℝ) : ℂ) := by
    intro i
    fin_cases i
    · exact n.e0
    · exact n.e1
    · change ⟪o, B 2⟫_ℂ = ((0 : ℝ) : ℂ)
      rw [ofReal_zero]
      exact con_orth (measurableSet_singleton 0) (mScp 2) (Set.disjoint_singleton_left.2 zero_Scp2) n.ho (n.hB 2)
  have Aball : ∀ ρ, 0.9 ≤ ρ → ρ ≤ 2 → Ash ρ η ⊆ Bal := fun ρ h1 h2 k hk => by
    have h := Ash_sq hk hη h1 h2
    have := abs_le.1 h.1
    show ‖k‖ ^ 2 ≤ 16; nlinarith
  have A0 : ∀ ρ, 0.9 ≤ ρ → ρ ≤ 2 → (0 : ℂ) ∉ Ash ρ η := fun ρ h1 h2 hk => by
    have h := (Ash_sq hk hη h1 h2).2
    rw [norm_zero] at h; norm_num at h
  have uo : ⟪u, o⟫_ℂ = 0 := con_orth (mAsh 1 η) (measurableSet_singleton 0) (Set.disjoint_singleton_right.2 (A0 1 (by norm_num) (by norm_num))) n.hu n.ho
  have vo : ⟪v, o⟫_ℂ = 0 := con_orth (mAsh q η) (measurableSet_singleton 0) (Set.disjoint_singleton_right.2 (A0 q (by linarith) (by linarith))) n.hv n.ho
  set B' : Fin 3 → X := fun i => B i - ((M i : ℝ) : ℂ) • o with hB'
  have cB' : ∀ i, R.Con (B' i) (Scp i) := by
    intro i
    have : ∀ (h : (0 : ℂ) ∈ Scp i), R.Con (B' i) (Scp i) := fun h => by
      simp only [hB']
      rw [sub_eq_add_neg, ← neg_smul]
      exact (n.hB i).add (mScp i) ((n.ho.mono (Set.singleton_subset_iff.2 h)).smul (mScp i) _)
    fin_cases i
    · exact this (by show ‖(0 : ℂ)‖ ^ 2 ≤ 4.001; norm_num)
    · exact this (by show ‖(0 : ℂ)‖ ^ 2 ≤ 4 * q ^ 2 + 0.001; rw [norm_zero]; nlinarith)
    · change R.Con (B 2 - (((0 : ℝ) : ℝ) : ℂ) • o) (Scp 2)
      rw [ofReal_zero, zero_smul, sub_zero]; exact n.hB 2
  -- the cubic terms do not see the constants
  have cub : ∀ {w : X} (_ : ⟪w, o⟫_ℂ = 0) {x : ℝ → Fin 3 → ℝ} (_ : ∀ i, Lb fun τ => x τ i), ∑ i, (⟪w, mult R (fun τ => x τ i) (B i)⟫_ℂ).re = ∑ i, (⟪w, R.rs (B' i) (bd fun τ => x τ i)⟫_ℂ).re := by
    intro w hw x hx
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mult_bd (hx i) (n.hB i) (Scp_bal i)]
    simp only [hB']
    rw [sub_eq_add_neg, ← neg_smul, R.rs_vadd (hx i).bmr, R.rs_vsmul (hx i).bmr, rs_eigen n.ho, inner_add_right, inner_smul_right, inner_smul_right, hw]; simp
  have quad : ∑ i, ∑ j, (⟪B i, mult R (fun τ => Gt D χ₀ τ i j) (B j)⟫_ℂ).re = ∑ i, ∑ j, (⟪B' i, R.rs (B' j) (bd fun τ => Gt D χ₀ τ i j)⟫_ℂ).re + ∑ i, ∑ j, M i * M j * Gt D χ₀ 0 i j := by
    have h := shift_form n.ho n.no h0 (g := fun k i j => bd (fun τ => Gt D χ₀ τ i j) k) fun i j => (lb_Gt hχ i j).bmr
    have e : ∀ i j, bd (fun τ => Gt D χ₀ τ i j) 0 = Gt D χ₀ 0 i j := fun i j => by
      rw [bd, indicator_of_mem (by show ‖(0 : ℂ)‖ ^ 2 ≤ 16; norm_num)]; simp
    simp only [e] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mult_bd (lb_Gt hχ i j) (n.hB j) (Scp_bal j)]
  -- the constants
  have const : 0 ≤ 3384 * t - 96 + 2 * (D.b₁ * ‖u‖ ^ 2 + D.b_q * ‖v‖ ^ 2) + ∑ i, ∑ j, M i * M j * Gt D χ₀ 0 i j := by
    have p := (posSemidef_iff_dotProduct_mulVec.1 hc.P3').2 ![1, ‖u‖ ^ 2, ‖v‖ ^ 2]
    have H1 := Data.H_11 hc.N_pos hc.I3.1
    have H2 := Data.H_qq hc.N_pos hc.I3.2
    have H3 := Data.H_1q hc.N_pos hc.hC_def hc.I4
    have H4 : D.K 0 1 0 = D.K 0 0 1 := K3_symm (D := D) 0 1 0
    have c0 := hχ.one 0 le_rfl (by norm_num)
    refine p.trans_eq ?_
    rw [star_trivial, psd3]
    simp only [Fin.sum_univ_three, Gt, c0, hM, Matrix.sub_apply, Matrix.smul_apply, Data.G, Data.K3, Data.Y, Data.H, ← H1, ← H2, ← H3]
    simp [H4]; ring
  -- the current
  have jpos : 0 ≤ (⟪J, mult R (fun τ => D.δ.eval τ) J⟫_ℂ).re := by
    have lδ : Lb fun τ => D.δ.eval τ := Lb.of_cont D.δ.continuous
    rw [mult_bd lδ n.hJ (Scp_bal 2), mask' (mScp 2) (mScp 2) n.hJ n.hJ lδ.bmr, inter_self]
    have hz : Bmr fun _ => (0 : ℝ) := ⟨measurable_const, 0, fun _ => by simp⟩
    have h := R.matpos (bmr_ind lδ.bmr (mScp 2)) hz hz hz.1 hz.1 hz.1 (fun k x y z => by
      have : 0 ≤ (Scp 2).indicator (bd fun τ => D.δ.eval τ) k := by
        by_cases hk : k ∈ Scp 2
        · rw [indicator_of_mem hk, bd, indicator_of_mem (Scp_bal 2 hk)]; exact hc.P1' _ hk.1 hk.2
        · rw [indicator_of_notMem hk]
      have := mul_nonneg this (sq_nonneg x)
      simpa using this) J 0 0
    have z0 : R.rs (0 : X) (fun _ => (0 : ℝ)) = 0 := by have := R.rs_vsmul hz 0 (0 : X); rwa [zero_smul, zero_smul] at this
    simpa [z0] using h
  have zpos : 0 ≤ ∑ n ∈ D.evn, ∑ i, ∑ j, D.Kn n i j * (⟪Z n i, Z n j⟫_ℂ).re := Finset.sum_nonneg fun m hm => form2 (hc.P3 m hm) (Z m)
  -- the matrix part
  have s1 := sq_part (mAsh 1 η) n.hu c1 B' g1
  have sq' := sq_part (mAsh q η) n.hv cq B' gq
  let E1 : Fin 3 → Fin 3 → ℂ → ℝ := fun i j => (Ash 1 η).indicator (bd fun τ => X1 τ i * X1 τ j)
  let Eq : Fin 3 → Fin 3 → ℂ → ℝ := fun i j => (Ash q η).indicator (bd fun τ => Xq τ i * Xq τ j)
  have b0 : ∀ i j, Bmr (bd fun τ => Gt D χ₀ τ i j) := fun i j => (lb_Gt hχ i j).bmr
  have b1 : ∀ i j, Bmr (E1 i j) := fun i j => bmr_ind ((c1 i).mul (c1 j)).bmr (mAsh 1 η)
  have bq : ∀ i j, Bmr (Eq i j) := fun i j => bmr_ind ((cq i).mul (cq j)).bmr (mAsh q η)
  let F : Fin 3 → Fin 3 → ℂ → ℝ := fun i j k => bd (fun τ => Gt D χ₀ τ i j) k + (-(1 / D.g₀1 t)) * E1 i j k + (-(1 / D.g₀q t)) * Eq i j k
  have bF : ∀ i j, Bmr (F i j) := fun i j => bmr_add (bmr_add (b0 i j) (bmr_smul (b1 i j) _)) (bmr_smul (bq i j) _)
  have mat : 0 ≤ ∑ i, ∑ j, (⟪B' i, R.rs (B' j) (F i j)⟫_ℂ).re := by
    have h := matpos3 (R := R) (S := fun k i j => (Scp i ∩ Scp j).indicator (F i j) k) (fun i j => bmr_ind (bF i j) ((mScp i).inter (mScp j))) (fun k i j => by
        rw [Set.inter_comm]
        congr 1
        funext k
        simp only [F, E1, Eq, Gt_symm _ i j, mul_comm (X1 _ i), mul_comm (Xq _ i)]) (fun k y => ?_) B'
    · refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      rw [mask' (mScp i) (mScp j) (cB' i) (cB' j) (bF i j)]
    · by_cases hk : k ∈ Bal
      · have h := symb_pos hc hχ hη g1 gq hX1 hXq k (fun i => (Scp i).indicator (fun _ => y i) k) fun i h => by by_contra h'; exact h (indicator_of_notMem h' _)
        refine h.trans_eq ?_
        have e1 : ∀ x : Fin 3 → ℝ, (x ⬝ᵥ fun i => (Scp i).indicator (fun _ => y i) k) ^ 2 = ∑ i, ∑ j, (Scp i).indicator (fun _ => y i) k * (x i * x j) * (Scp j).indicator (fun _ => y j) k := fun x => by
          rw [dotProduct, sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have e2 : ∀ (s : Set ℂ) (x : ℝ → Fin 3 → ℝ), s.indicator (fun k => (x (‖k‖ ^ 2) ⬝ᵥ fun i => (Scp i).indicator (fun _ => y i) k) ^ 2) k
            = ∑ i, ∑ j, (Scp i).indicator (fun _ => y i) k * s.indicator (bd fun τ => x τ i * x τ j) k * (Scp j).indicator (fun _ => y j) k := fun s x => by
          by_cases hs : k ∈ s
          · simp only [indicator_of_mem hs, e1, bd, indicator_of_mem hk]
          · simp only [indicator_of_notMem hs, mul_zero, zero_mul, Finset.sum_const_zero]
        have e3 : ∀ (s : Set ℂ) (x : ℝ → Fin 3 → ℝ), s.indicator (fun k' => (x (‖k'‖ ^ 2) ⬝ᵥ fun i => (Scp i).indicator (fun _ => y i) k) ^ 2) k = s.indicator (fun k => (x (‖k‖ ^ 2) ⬝ᵥ fun i => (Scp i).indicator (fun _ => y i) k) ^ 2) k := fun s x => by
          by_cases hs : k ∈ s
          · simp only [indicator_of_mem hs]
          · simp only [indicator_of_notMem hs]
        rw [e3, e3, e2, e2, psd3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : k ∈ Scp i <;> by_cases hj : k ∈ Scp j <;> simp only [indicator_of_mem, indicator_of_notMem, hi, hj, mem_inter_iff, and_self, and_true, and_false, not_false_eq_true, mul_zero, zero_mul, sub_zero]
        simp only [F, E1, Eq, bd, indicator_of_mem hk]; ring
      · refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_).ge
        rw [indicator_of_notMem (fun h : k ∈ Scp i ∩ Scp j => hk (Scp_bal i h.1))]; ring
  have split : ∑ i, ∑ j, (⟪B' i, R.rs (B' j) (F i j)⟫_ℂ).re = ∑ i, ∑ j, (⟪B' i, R.rs (B' j) (bd fun τ => Gt D χ₀ τ i j)⟫_ℂ).re
      - 1 / D.g₀1 t * ∑ i, ∑ j, (⟪B' i, R.rs (B' j) (E1 i j)⟫_ℂ).re - 1 / D.g₀q t * ∑ i, ∑ j, (⟪B' i, R.rs (B' j) (Eq i j)⟫_ℂ).re := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := rs_comb (R := R) (b0 i j) (b1 i j) (bq i j) (-(1 / D.g₀1 t)) (-(1 / D.g₀q t)) (B' j)
    simp only [F]
    rw [h, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, add_re, add_re, re_ofReal_mul, re_ofReal_mul]; ring
  rw [split] at mat
  rw [SigV, cub uo c1, cub vo cq, quad]
  linarith
end P81
end Dodecagonal
