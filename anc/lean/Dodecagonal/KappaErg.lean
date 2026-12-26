import Dodecagonal.Tau9
import Dodecagonal.Kappa
import Dodecagonal.Trig

/-! # Proposition 4.3 for ergodic fields -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex Flow
open scoped ENNReal InnerProductSpace
attribute [local irreducible] starSet M4 M2 M3 at4

/-- `κ` is admissible in the inequality between stars, for all ergodic fields -/
def BetweenConst (κ : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [VAddInvariantMeasure ℂ Ω P] [ErgodicVAdd ℂ Ω P] (f : Ω → ℝ) (hf : MemLp f 4 P), SharpField P f →
    ∀ᵐ ω ∂P, ∑' u : StarI, (M4 (starSet u) (ampl (toL4 hf) ω)).re
        + κ * ((∫ ω, f ω ^ 2 ∂P) ^ 2 - ∑' u : StarI, M2 (starSet u) (ampl (toL4 hf) ω) ^ 2) ≤ ∫ ω, f ω ^ 4 ∂P

namespace Trig
variable {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq d] (T : Trig d ι) (b : d → ℂ)

lemma ch_memLp (n : d → ℤ) : MemLp (ch n : Flow b → ℂ) 4 (haar b) :=
  MemLp.of_bound (ch_continuous n).aestronglyMeasurable 1 (Eventually.of_forall fun l => (ch_norm n l).le)

/-- the amplitudes of the ergodic field of a trigonometric polynomial -/
lemma ampl_eq (hb : ∀ n : d → ℤ, kv b n = 0 → n = 0) [ErgodicVAdd ℂ (Flow b) (haar b)] : ∀ᵐ l ∂(haar b), ∀ k, ampl (toL4 (T.f_memLp b)) l k = ∑ i, if kv b (T.n i) = k then T.c i * ch (T.n i) l else 0 := by
  classical
  set E : ι → Lp ℂ 4 (haar b) := fun i => (ch_memLp b (T.n i)).toLp _ with hE
  have h1 : toL4 (T.f_memLp b) = ∑ i, T.c i • E i := by
    apply Lp.ext
    have h2 : ∀ᵐ l ∂(haar b), ∀ i, (T.c i • E i : Lp ℂ 4 (haar b)) l = T.c i * ch (T.n i) l := by
      rw [ae_all_iff]; intro i
      filter_upwards [Lp.coeFn_smul (T.c i) (E i), (ch_memLp b (T.n i)).coeFn_toLp] with l a b
      rw [a, Pi.smul_apply, hE, b, smul_eq_mul]
    filter_upwards [toL4_coe (T.f_memLp b), Lp.coeFn_finsetSum Finset.univ fun i => T.c i • E i, h2] with l a c e
    rw [a, c, Finset.sum_apply, ← T.fC_eq]
    exact Finset.sum_congr rfl fun i _ => (e i).symm
  have h3 : ∀ i, T.c i • E i ∈ (R4 (haar b)).eig (kv b (T.n i)) := by
    intro i
    refine Submodule.smul_mem _ _ ((R4 (haar b)).mem_eig.2 fun x => ?_)
    apply Lp.ext
    filter_upwards [R4_coe x (E i), Lp.coeFn_smul ((starRingEnd ℂ) (chr (kv b (T.n i)) x)) (E i), ae_shift (haar b) x (ch_memLp b (T.n i)).coeFn_toLp, (ch_memLp b (T.n i)).coeFn_toLp] with l a c e g
    rw [a, c, Pi.smul_apply, hE, e, g, ch_vadd, smul_eq_mul, ← chr_neg_left, chr, inner_neg_left]
    push_cast; rw [_root_.neg_neg]
  have h4 : ∀ k, at4 k (toL4 (T.f_memLp b)) = ∑ i, if kv b (T.n i) = k then T.c i • E i else 0 := by
    intro k
    rw [h1, at4_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · subst h; exact at4_self (h3 i)
    · exact at4_ne (fun h' => h h'.symm) (h3 i)
  have h5 : ∀ i j, kv b (T.n i) = kv b (T.n j) → i = j := by
    intro i j h
    have h6 : kv b (T.n i - T.n j) = 0 := by rw [sub_eq_add_neg, kv_add, kv_neg, h, add_neg_cancel]
    exact T.inj (sub_eq_zero.1 (hb _ h6))
  have h6 : ∀ i, at4 (kv b (T.n i)) (toL4 (T.f_memLp b)) = T.c i • E i := by
    intro i
    rw [h4, Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ hj; exact if_neg fun h => hj (h5 _ _ h)
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : ∀ᵐ l ∂(haar b), ∀ i, (T.c i • E i : Lp ℂ 4 (haar b)) l = T.c i * ch (T.n i) l := by
    rw [ae_all_iff]; intro i
    filter_upwards [Lp.coeFn_smul (T.c i) (E i), (ch_memLp b (T.n i)).coeFn_toLp] with l a b
    rw [a, Pi.smul_apply, hE, b, smul_eq_mul]
  have h0 : ∀ i, T.c i • E i = 0 → T.c i = 0 := by
    intro i h
    by_contra hc
    have h7 : E i = 0 := (smul_eq_zero.1 h).resolve_left hc
    have h8 := (ch_memLp b (T.n i)).coeFn_toLp
    have h9 : ∀ᵐ l ∂(haar b), False := by
      filter_upwards [h8, Lp.coeFn_zero ℂ 4 (haar b)] with l a c
      have h10 : E i l = 0 := by rw [h7, c]; rfl
      have h11 := ch_norm (T.n i) l
      rw [← a, h10, norm_zero] at h11
      exact zero_ne_one h11
    exact h9.exists.elim fun _ h => h
  filter_upwards [h2] with l hl k
  by_cases hk : ∃ i, kv b (T.n i) = k
  · obtain ⟨i, rfl⟩ := hk
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj (h5 _ _ h)) (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, ampl, h6]
    split_ifs with h
    · rw [h0 i h, zero_mul]
    · exact hl i
  · push Not at hk
    rw [Finset.sum_eq_zero fun i _ => if_neg (hk i), ampl, h4, Finset.sum_eq_zero fun i _ => if_neg (hk i), if_pos rfl]
end Trig

namespace Kappa
open Finset

/-- the family of the paper as a trigonometric polynomial on a torus -/
noncomputable def tr (ε : ℝ) : Trig (Fin 2) (Fin 6) where
  n := fun i => ![(pv i).1, (pv i).2]
  c := fun i => (av ε i : ℂ)
  neg := ng
  inj := by decide
  n_neg := by decide
  c_neg := fun i => by
    have h1 : ∀ i, cf (ng i) = cf i ∧ dg (ng i) = dg i := by decide
    rw [conj_ofReal, av, av, (h1 i).1, (h1 i).2]
noncomputable def bb : Fin 2 → ℂ := ![1, k0]
lemma kv_bb (n : Fin 2 → ℤ) : kv bb n = n 0 + n 1 * k0 := by
  rw [kv, Fin.sum_univ_two]; simp [bb]
lemma bb_indep (n : Fin 2 → ℤ) (h : kv bb n = 0) : n = 0 := by
  rw [kv_bb] at h
  obtain ⟨a, b⟩ := comb_zero h
  funext i; fin_cases i
  · exact a
  · exact b
lemma kv_tr (ε : ℝ) (i : Fin 6) : kv bb ((tr ε).n i) = w i := by rw [kv_bb]; rfl

theorem upper_ergodic {κ : ℝ} (h : BetweenConst κ) : κ ≤ 3 / 2 := by
  refine upper_of_family fun ε _ => ?_
  have hE : ErgodicVAdd ℂ (Flow bb) (haar bb) := ergodic bb_indep
  have hS : SharpField (haar bb) ((tr ε).f bb) := (tr ε).sharp bb fun i _ => by rw [kv_tr]; exact wK i
  have h1 := h (Flow bb) (haar bb) ((tr ε).f bb) ((tr ε).f_memLp bb) hS
  obtain ⟨l, h2, h3⟩ := (h1.and ((tr ε).ampl_eq bb bb_indep)).exists
  have e1 : ∀ i, ampl (toL4 ((tr ε).f_memLp bb)) l (w i) = av ε i * ch ((tr ε).n i) l := by
    intro i
    rw [h3, sum_eq_single i]
    · rw [kv_tr, if_pos rfl]; rfl
    · intro j _ hj; rw [kv_tr]; exact if_neg fun h => hj (w_inj h)
    · intro h; exact absurd (mem_univ i) h
  have e0 : ∀ k, (∀ i, w i ≠ k) → ampl (toL4 ((tr ε).f_memLp bb)) l k = 0 := by
    intro k hk
    rw [h3]; exact sum_eq_zero fun i _ => by rw [kv_tr]; exact if_neg (hk i)
  have a0 : ∀ k, (∀ i, w i ≠ k) → a ε k = 0 := fun k hk => sum_eq_zero fun i _ => if_neg (hk i)
  have m2 : ∀ A : Finset ℂ, M2 A (ampl (toL4 ((tr ε).f_memLp bb)) l) = M2 A (a ε) := by
    intro A
    rw [M2, M2]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : ∃ i, w i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [e1, a_w, norm_mul, ch_norm, mul_one]
    · push Not at hk; rw [e0 k hk, a0 k hk]
  have m4 : ∀ A : Finset ℂ, M4 A (ampl (toL4 ((tr ε).f_memLp bb)) l) = M4 A (a ε) := by
    intro A
    rw [M4, M4]
    refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    split_ifs with hs
    swap
    · rfl
    by_cases h1 : ∃ i, w i = k
    swap
    · push Not at h1; rw [e0 k h1, a0 k h1]; ring
    by_cases h2 : ∃ i, w i = k'
    swap
    · push Not at h2; rw [e0 k' h2, a0 k' h2]; ring
    by_cases h3 : ∃ i, w i = m
    swap
    · push Not at h3; rw [e0 m h3, a0 m h3]; ring
    by_cases h4 : ∃ i, w i = n
    swap
    · push Not at h4; rw [e0 n h4, a0 n h4]; ring
    obtain ⟨i, rfl⟩ := h1
    obtain ⟨i', rfl⟩ := h2
    obtain ⟨j, rfl⟩ := h3
    obtain ⟨j', rfl⟩ := h4
    have h5 : (tr ε).n i + (tr ε).n i' + (tr ε).n j + (tr ε).n j' = 0 := by
      apply bb_indep; rw [kv_add, kv_add, kv_add, kv_tr, kv_tr, kv_tr, kv_tr]; exact hs
    have h6 : ch ((tr ε).n i) l * ch ((tr ε).n i') l * ch ((tr ε).n j) l * ch ((tr ε).n j') l = 1 := by
      rw [← ch_add, ← ch_add, ← ch_add, h5, ch_zero]
    simp only [e1, a_w]
    linear_combination (av ε i * av ε i' * av ε j * av ε j' : ℂ) * h6
  simp only [m2, m4] at h2
  have h0 : ∀ k, k ∉ T univ → a ε k = 0 := fun k hk => a0 k fun i hi => hk (hi ▸ mem_image_of_mem _ (mem_univ i))
  have x2 : ∀ u : StarI, M2 (starSet u) (a ε) = M2 (onStar (T univ) u.1) (a ε) := fun u => (onStar_extend T_K h0 u).1.symm
  have x4 : ∀ u : StarI, M4 (starSet u) (a ε) = M4 (onStar (T univ) u.1) (a ε) := fun u => (onStar_extend T_K h0 u).2.2.symm
  have t4 : ∑' u : StarI, (M4 (starSet u) (a ε)).re = ∑ u ∈ stars (T univ), (M4 (onStar (T univ) u) (a ε)).re := by
    rw [tsum_eq_sum (s := starsI (T univ)) (fun u hu => by rw [x4, onStar_empty hu, M4]; simp)]
    simp only [x4]
    exact sum_starsI T_K (fun u => (M4 (onStar (T univ) u) (a ε)).re)
  have t2 : ∑' u : StarI, M2 (starSet u) (a ε) ^ 2 = ∑ u ∈ stars (T univ), M2 (onStar (T univ) u) (a ε) ^ 2 := by
    rw [tsum_eq_sum (s := starsI (T univ)) (fun u hu => by rw [x2, onStar_empty hu, M2]; simp)]
    simp only [x2]
    exact sum_starsI T_K (fun u => M2 (onStar (T univ) u) (a ε) ^ 2)
  rw [t4, t2] at h2
  have x : ∫ l, (tr ε).f bb l ^ 2 ∂(haar bb) = M2 (T univ) (a ε) := by
    rw [Trig.mean2, M2_T]
    exact sum_congr rfl fun i _ => by rw [show (tr ε).c i = (av ε i : ℂ) from rfl, norm_real, Real.norm_eq_abs, sq_abs]
  have y : ∫ l, (tr ε).f bb l ^ 4 ∂(haar bb) = (M4 (T univ) (a ε)).re := by
    have h7 := (tr ε).mean4 bb
    have h8 : M4 (T univ) (a ε) = ∑ i, ∑ j, ∑ k, ∑ m, if (tr ε).n i + (tr ε).n j + (tr ε).n k + (tr ε).n m = 0 then (tr ε).c i * (tr ε).c j * (tr ε).c k * (tr ε).c m else 0 := by
      have inj : ∀ x ∈ (univ : Finset (Fin 6)), ∀ y ∈ (univ : Finset (Fin 6)), w x = w y → x = y := fun x _ y _ h => w_inj h
      rw [M4, T]
      simp only [sum_image inj, a_w]
      refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
      have h9 : w i + w i' + w j + w j' = 0 ↔ (tr ε).n i + (tr ε).n i' + (tr ε).n j + (tr ε).n j' = 0 := by
        rw [← kv_tr ε, ← kv_tr ε, ← kv_tr ε, ← kv_tr ε, ← kv_add, ← kv_add, ← kv_add]
        exact ⟨fun h => bb_indep _ h, fun h => by rw [h, kv_zero]⟩
      simp only [h9]; rfl
    rw [h8, ← h7, ofReal_re]
  rwa [x, y] at h2

/-- **Proposition 4.3**: the best constant in the inequality between stars (for all ergodic fields with `Lφ = 0`) lies in `[17/20, 3/2]`. -/
theorem proposition_4_3_ergodic : sSup {κ : ℝ | BetweenConst κ} ∈ Set.Icc (17 / 20 : ℝ) (3 / 2) := by
  have h : (17 / 20 : ℝ) ∈ {κ : ℝ | BetweenConst κ} := by
    intro Ω _ _ _ P _ _ _ f hf hs
    filter_upwards [theorem_4_1 hf hs] with ω h
    exact h.2
  exact ⟨le_csSup ⟨3 / 2, fun κ hκ => upper_ergodic hκ⟩ h, csSup_le ⟨_, h⟩ fun κ hκ => upper_ergodic hκ⟩
end Kappa
end Dodecagonal
