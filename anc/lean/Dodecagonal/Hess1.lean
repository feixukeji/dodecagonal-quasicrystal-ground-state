import Dodecagonal.Bounded

/-! # Second-order estimate of the forms vanishing on the circles -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped InnerProductSpace ENNReal

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

lemma jet_add (j k : ℕ) (a b : smAlg Ω) : (fieldTr P).jet j k (a + b) = (fieldTr P).jet j k a + (fieldTr P).jet j k b := by
  have h : ∀ (D : Derivation ℂ (smAlg Ω) (smAlg Ω)) (n : ℕ) (x y : smAlg Ω), D^[n] (x + y) = D^[n] x + D^[n] y := by
    intro D n
    induction n with
    | zero => intro x y; rfl
    | succ n ih => intro x y; rw [Function.iterate_succ_apply, map_add, ih]; rfl
  rw [DiffTr.jet, h, h]; rfl
lemma jet_smul (j k : ℕ) (c : ℂ) (a : smAlg Ω) : (fieldTr P).jet j k (c • a) = c • (fieldTr P).jet j k a := by
  have h : ∀ (D : Derivation ℂ (smAlg Ω) (smAlg Ω)) (n : ℕ) (x : smAlg Ω), D^[n] (c • x) = c • D^[n] x := by
    intro D n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply, D.map_smul, ih]; rfl
  rw [DiffTr.jet, h, h]; rfl

/-- products that differ by small terms -/
lemma prod_diff {I : Type*} [Fintype I] [DecidableEq I] (X Y D : I → smAlg Ω) (i : I) (e : ℂ) (hi : X i = Y i) (h : ∀ l, l ≠ i → X l = Y l + e • D l)
    (B : I → ℝ) (hX : ∀ l, l ≠ i → ∀ ω, ‖(X l).1 ω‖ ≤ B l) (hY : ∀ l, l ≠ i → ∀ ω, ‖(Y l).1 ω‖ ≤ B l) :
    ‖meanL P (∏ l, X l) - meanL P (∏ l, Y l)‖ ≤ ‖e‖ * ∑ l ∈ Finset.univ.erase i, n2 P (Y i) * n2 P (D l) * ∏ j ∈ (Finset.univ.erase i).erase l, |B j| := by
  have key : ∀ S : Finset I, i ∉ S → ‖meanL P (∏ l, S.piecewise X Y l) - meanL P (∏ l, Y l)‖ ≤ ‖e‖ * ∑ l ∈ S, n2 P (Y i) * n2 P (D l) * ∏ j ∈ (Finset.univ.erase i).erase l, |B j| := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert l S hl ih =>
      intro hiS
      have hil : l ≠ i := fun h' => hiS (h' ▸ Finset.mem_insert_self l S)
      have hiS' : i ∉ S := fun h' => hiS (Finset.mem_insert_of_mem h')
      set Z := S.piecewise X Y with hZ
      have hZl : Z l = Y l := by rw [hZ, Finset.piecewise_eq_of_notMem _ _ _ hl]
      have e1 : (insert l S).piecewise X Y = Function.update Z l (X l) := Finset.piecewise_insert S X Y l
      have e2 : ∏ j, (insert l S).piecewise X Y j = ∏ j, Z j + e • ∏ j, Function.update Z l (D l) j := by
        rw [e1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← Finset.mul_prod_erase _ (Function.update Z l (D l)) (Finset.mem_univ l), ← Finset.mul_prod_erase _ Z (Finset.mem_univ l),
          Function.update_self, Function.update_self, h l hil, hZl]
        have e3 : ∀ x : smAlg Ω, ∏ j ∈ Finset.univ.erase l, Function.update Z l x j = ∏ j ∈ Finset.univ.erase l, Z j := fun x =>
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [e3, e3, add_mul, smul_mul_assoc]
      rw [e2, map_add, map_smul, smul_eq_mul, Finset.sum_insert hl, mul_add, add_sub_right_comm, add_comm]
      refine (norm_add_le _ _).trans (add_le_add ?_ (ih hiS'))
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h3 := prod_est (P := P) (Function.update Z l (D l)) hil.symm B (fun j hj1 hj2 ω => by
        rw [Function.update_of_ne hj2, hZ]
        by_cases hj : j ∈ S
        · rw [Finset.piecewise_eq_of_mem _ _ _ hj]; exact hX j hj1 ω
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]; exact hY j hj1 ω)
      rw [Function.update_self, Function.update_of_ne hil.symm, hZ, Finset.piecewise_eq_of_notMem _ _ _ hiS'] at h3
      exact h3
  have h1 := key (Finset.univ.erase i) (Finset.notMem_erase _ _)
  have h2 : (Finset.univ.erase i).piecewise X Y = X := by
    funext j
    by_cases hj : j = i
    · subst hj; rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.notMem_erase _ _), hi]
    · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)]
  rwa [h2] at h1
end

section ideal
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- the constant of the second-order estimate for one monomial -/
noncomputable def Kmon (Cs : ℕ → ℕ → ℝ) (M : ℝ) (i : I) (s : I × Bool →₀ ℕ) : ℝ :=
  ∑ l ∈ Finset.univ.erase i, |Cs (s (i, false)) (s (i, true))| * |Cs (s (l, false)) (s (l, true))| * ∏ j ∈ (Finset.univ.erase i).erase l, |Cs (s (j, false)) (s (j, true)) * M|

theorem ideal_hess {ρ : I → ℝ} (hI : ∀ i : I, ∃ j, j ≠ i) {m : MvPolynomial (I × Bool) ℂ} (hm : m ∈ cirIdeal ρ) (Cs : ℕ → ℕ → ℝ) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
      (U v : I → smAlg Ω) (M' : ℝ), (∀ i, Adm P Cs M (ρ i) (U i)) → (∀ i, n2 P (shellOp P (ρ i) (U i)) = 0) → (∀ i, Adm P Cs M' (ρ i) (v i)) → ∃ c : ℂ, ∀ e : ℝ, (∀ i, Adm P Cs M (ρ i) (U i + (e : ℂ) • v i)) →
        ‖meanL P ((fieldTr P).act (fun i => U i + (e : ℂ) • v i) m) - e * c‖ ≤ e ^ 2 * (K * ((∑ i, n2 P (shellOp P (ρ i) (v i))) * ∑ i, n2 P (v i))) := by
  obtain ⟨n, hn⟩ := act_ideal.{u} hm
  refine ⟨∑ i, ∑ s ∈ (n i).support, ‖(n i).coeff s‖ * Kmon Cs M i s, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity),
    fun Ω _ _ _ P _ _ U v M' hU hUs hv => ?_⟩
  refine ⟨∑ i, meanL P ((fieldTr P).act (Function.update U i (shellOp P (ρ i) (v i))) (n i)), fun e hF => ?_⟩
  set F := fun i => U i + (e : ℂ) • v i with hFdef
  have h1 := hn (smAlg Ω) (fieldTr P) F
  change meanL P ((fieldTr P).act F m) = ∑ i, meanL P ((fieldTr P).act (Function.update F i (shellOp P (ρ i) (F i))) (n i)) at h1
  have hs : ∀ i, shellOp P (ρ i) (F i) = shellOp P (ρ i) (U i) + (e : ℂ) • shellOp P (ρ i) (v i) := by
    intro i
    rw [shell_op, shell_op, shell_op, hFdef]
    simp only
    rw [map_add, map_smul]
  have h2 : ∀ (g : I → smAlg Ω) (i : I), (fieldTr P).act g (n i) = ∑ s ∈ (n i).support, (n i).coeff s • (fieldTr P).mon g s := by
    intro g i
    conv_lhs => rw [(n i).as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => DiffTr.act_monomial _ _ _ _
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  set A := ∑ i, n2 P (shellOp P (ρ i) (v i)) with hA
  set V := ∑ i, n2 P (v i) with hV
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => n2_nonneg _ _
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => n2_nonneg _ _
  rw [Finset.sum_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [h2, h2, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  -- the shell factor carries one power of `e`
  have h3 : meanL P ((fieldTr P).mon (Function.update F i (shellOp P (ρ i) (F i))) s) = (e : ℂ) • meanL P ((fieldTr P).mon (Function.update F i (shellOp P (ρ i) (v i))) s) := by
    have g0 : (fieldTr P).mon (Function.update F i (shellOp P (ρ i) (F i))) s
        = (fieldTr P).mon (Function.update F i (shellOp P (ρ i) (U i))) s + (e : ℂ) • (fieldTr P).mon (Function.update F i (shellOp P (ρ i) (v i))) s := by
      have g1 : ∀ x : smAlg Ω, (fieldTr P).mon (Function.update F i x) s = (fieldTr P).jet (s (i, false)) (s (i, true)) x * ∏ l ∈ Finset.univ.erase i, (fieldTr P).jet (s (l, false)) (s (l, true)) (F l) := by
        intro x
        rw [DiffTr.mon, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [g1, g1, g1, hs, jet_add, jet_smul, add_mul, smul_mul_assoc]
    obtain ⟨j, hj⟩ := hI i
    have g2 := prod_est (P := P) (fun l => (fieldTr P).jet (s (l, false)) (s (l, true)) (Function.update F i (shellOp P (ρ i) (U i)) l)) hj.symm
      (fun l => Cs (s (l, false)) (s (l, true)) * M) (fun l hl _ ω => by
        simp only [Function.update_of_ne hl]; exact (hF l).sup _ _ ω)
    have g3 : n2 P ((fieldTr P).jet (s (i, false)) (s (i, true)) (shellOp P (ρ i) (U i))) = 0 :=
      le_antisymm (((hU i).l2' _ _).trans_eq (by rw [hUs i, mul_zero])) (n2_nonneg _ _)
    simp only [Function.update_self] at g2
    rw [g3, zero_mul, zero_mul] at g2
    have g4 : meanL P ((fieldTr P).mon (Function.update F i (shellOp P (ρ i) (U i))) s) = 0 := norm_le_zero_iff.1 g2
    rw [g0, map_add, map_smul, g4, zero_add]
  rw [h3, smul_eq_mul]
  have h4 := prod_diff (P := P) (fun l => (fieldTr P).jet (s (l, false)) (s (l, true)) (Function.update F i (shellOp P (ρ i) (v i)) l))
    (fun l => (fieldTr P).jet (s (l, false)) (s (l, true)) (Function.update U i (shellOp P (ρ i) (v i)) l)) (fun l => (fieldTr P).jet (s (l, false)) (s (l, true)) (v l)) i (e : ℂ)
    (by simp only [Function.update_self]) (fun l hl => by simp only [Function.update_of_ne hl]; rw [hFdef]; simp only; rw [jet_add, jet_smul]) (fun l => Cs (s (l, false)) (s (l, true)) * M)
    (fun l hl ω => by simp only [Function.update_of_ne hl]; exact (hF l).sup _ _ ω) (fun l hl ω => by simp only [Function.update_of_ne hl]; exact (hU l).sup _ _ ω)
  simp only [Function.update_self] at h4
  change ‖meanL P ((fieldTr P).mon _ s) - meanL P ((fieldTr P).mon _ s)‖ ≤ _ at h4
  have e5 : (n i).coeff s * (e * meanL P ((fieldTr P).mon (Function.update F i (shellOp P (ρ i) (v i))) s)) - e * ((n i).coeff s * meanL P ((fieldTr P).mon (Function.update U i (shellOp P (ρ i) (v i))) s))
      = (n i).coeff s * (e * (meanL P ((fieldTr P).mon (Function.update F i (shellOp P (ρ i) (v i))) s) - meanL P ((fieldTr P).mon (Function.update U i (shellOp P (ρ i) (v i))) s))) := by ring
  rw [e5, norm_mul, norm_mul]
  have h6 : ∑ l ∈ Finset.univ.erase i, n2 P ((fieldTr P).jet (s (i, false)) (s (i, true)) (shellOp P (ρ i) (v i))) * n2 P ((fieldTr P).jet (s (l, false)) (s (l, true)) (v l))
      * ∏ j ∈ (Finset.univ.erase i).erase l, |Cs (s (j, false)) (s (j, true)) * M| ≤ Kmon Cs M i s * (A * V) := by
    rw [Kmon, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    have g1 : n2 P ((fieldTr P).jet (s (i, false)) (s (i, true)) (shellOp P (ρ i) (v i))) ≤ |Cs (s (i, false)) (s (i, true))| * A :=
      ((hv i).l2' _ _).trans (mul_le_mul (le_abs_self _) (Finset.single_le_sum (f := fun i => n2 P (shellOp P (ρ i) (v i))) (fun _ _ => n2_nonneg _ _) (Finset.mem_univ i)) (n2_nonneg _ _) (abs_nonneg _))
    have g2 : n2 P ((fieldTr P).jet (s (l, false)) (s (l, true)) (v l)) ≤ |Cs (s (l, false)) (s (l, true))| * V :=
      ((hv l).l2 _ _).trans (mul_le_mul (le_abs_self _) (Finset.single_le_sum (f := fun i => n2 P (v i)) (fun _ _ => n2_nonneg _ _) (Finset.mem_univ l)) (n2_nonneg _ _) (abs_nonneg _))
    have g3 := mul_le_mul g1 g2 (n2_nonneg _ _) (mul_nonneg (abs_nonneg _) hA0)
    exact (mul_le_mul_of_nonneg_right g3 (Finset.prod_nonneg fun _ _ => abs_nonneg _)).trans (le_of_eq (by ring))
  have h7 := h4.trans (mul_le_mul_of_nonneg_left h6 (norm_nonneg _))
  have h8 : ‖(e : ℂ)‖ * ‖(e : ℂ)‖ = e ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_mul_abs_self, sq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (norm_nonneg _)) (norm_nonneg _)).trans (le_of_eq ?_)
  rw [← h8]; ring
end ideal

theorem Nul.hess {Φ : Fnl.{u}} (h : Nul Φ) (Cs : ℕ → ℕ → ℝ) (M : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b v w : smAlg Ω) (M' : ℝ), Adm P Cs M 1 a → Adm P Cs M rr b → n2 P (shellOp P 1 a) = 0 → n2 P (shellOp P rr b) = 0 →
      Adm P Cs M' 1 v → Adm P Cs M' rr w → ∃ c : ℂ, ∀ e : ℝ, Adm P Cs M 1 (a + (e : ℂ) • v) → Adm P Cs M rr (b + (e : ℂ) • w) →
        ‖Φ (smAlg Ω) (fieldTr P) (a + (e : ℂ) • v) (b + (e : ℂ) • w) - e * c‖ ≤ e ^ 2 * (K * (dfc P v w * (n2 P v + n2 P w))) := by
  induction h with
  | @form n ty m hm hn =>
    have hI : ∀ i : Fin n, ∃ j, j ≠ i := fun i => by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne i
    obtain ⟨K, hK, h⟩ := ideal_hess.{u} hI hm Cs M
    refine ⟨K * (n * n), by positivity, fun Ω _ _ _ P _ _ a b v w M' ha hb ha' hb' hv hw => ?_⟩
    obtain ⟨c, hc⟩ := h Ω P (fun i => cond (ty i) b a) (fun i => cond (ty i) w v) M' (fun i => by cases ty i; exacts [ha, hb]) (fun i => by cases ty i; exacts [ha', hb']) (fun i => by cases ty i; exacts [hv, hw])
    refine ⟨c, fun e h1 h2 => ?_⟩
    have h3 := hc e (fun i => by cases ty i; exacts [h1, h2])
    have e3 : (fun i => cond (ty i) b a + (e : ℂ) • cond (ty i) w v) = fun i => cond (ty i) (b + (e : ℂ) • w) (a + (e : ℂ) • v) := by funext i; cases ty i <;> rfl
    rw [e3] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg e))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have e1 : ∑ i, n2 P (shellOp P (rsq (ty i)) (cond (ty i) w v)) ≤ n * dfc P v w := by
      refine (Finset.sum_le_card_nsmul Finset.univ _ (dfc P v w) fun i _ => ?_).trans_eq (by simp)
      cases ty i
      · exact le_add_of_nonneg_right (n2_nonneg _ _)
      · exact le_add_of_nonneg_left (n2_nonneg _ _)
    have e2 : ∑ i, n2 P (cond (ty i) w v) ≤ n * (n2 P v + n2 P w) := by
      refine (Finset.sum_le_card_nsmul Finset.univ _ (n2 P v + n2 P w) fun i _ => ?_).trans_eq (by simp [mul_add])
      cases ty i
      · exact le_add_of_nonneg_right (n2_nonneg _ _)
      · exact le_add_of_nonneg_left (n2_nonneg _ _)
    refine (mul_le_mul e1 e2 (Finset.sum_nonneg fun _ _ => n2_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) (dfc_nonneg _ _ _))).trans_eq (by ring)
  | add _ _ ih1 ih2 =>
    obtain ⟨K1, h1, e1⟩ := ih1
    obtain ⟨K2, h2, e2⟩ := ih2
    refine ⟨K1 + K2, by positivity, fun Ω _ _ _ P _ _ a b v w M' ha hb ha' hb' hv hw => ?_⟩
    obtain ⟨c1, f1⟩ := e1 Ω P a b v w M' ha hb ha' hb' hv hw
    obtain ⟨c2, f2⟩ := e2 Ω P a b v w M' ha hb ha' hb' hv hw
    refine ⟨c1 + c2, fun e h3 h4 => ?_⟩
    rw [add_mul, mul_add, mul_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (f1 e h3 h4) (f2 e h3 h4))
  | smul c _ ih =>
    obtain ⟨K1, h1, e1⟩ := ih
    refine ⟨‖c‖ * K1, by positivity, fun Ω _ _ _ P _ _ a b v w M' ha hb ha' hb' hv hw => ?_⟩
    obtain ⟨c1, f1⟩ := e1 Ω P a b v w M' ha hb ha' hb' hv hw
    refine ⟨c * c1, fun e h3 h4 => ?_⟩
    rw [mul_left_comm, ← mul_sub, norm_mul, mul_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (f1 e h3 h4) (norm_nonneg _)
end Dodecagonal
