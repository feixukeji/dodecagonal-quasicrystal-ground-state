import Mathlib

/-! # The scalar argument of Section 6, for countably many stars -/

namespace Dodecagonal.Scalar
open Finset Filter Topology

variable {ι : Type*} {M E : ι → ℝ}

lemma pairs_finset {m : ℝ} (hM : ∀ i, 0 ≤ M i) (hm : ∀ i, M i ≤ m) (s : Finset ι) :
    2 * m * (∑ i ∈ s, M i - m) ≤ (∑ i ∈ s, M i) ^ 2 - ∑ i ∈ s, M i ^ 2 ∧
      0 ≤ (∑ i ∈ s, M i) ^ 2 - ∑ i ∈ s, M i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; nlinarith [sq_nonneg m]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h1 : 0 ≤ ∑ i ∈ s, M i := Finset.sum_nonneg fun i _ => hM i
    have h2 := hM i
    have h3 := hm i
    generalize ∑ i ∈ s, M i = S at *
    generalize ∑ i ∈ s, M i ^ 2 = S2 at *
    refine ⟨?_, by nlinarith [ih.2, mul_nonneg h1 h2]⟩
    by_cases h : m ≤ S
    · nlinarith [ih.1, mul_nonneg h2 (sub_nonneg.2 h)]
    · push Not at h
      nlinarith [ih.2, mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h.le)]

lemma single_finset (hM : ∀ i, 0 ≤ M i) (i₀ : ι) (s : Finset ι) (hi : i₀ ∈ s) :
    2 * M i₀ * (∑ i ∈ s, M i - M i₀) ≤ (∑ i ∈ s, M i) ^ 2 - ∑ i ∈ s, M i ^ 2 := by
  classical
  rw [← Finset.add_sum_erase s M hi, ← Finset.add_sum_erase s (fun i => M i ^ 2) hi]
  have h1 : ∑ i ∈ s.erase i₀, M i ^ 2 ≤ (∑ i ∈ s.erase i₀, M i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hM i
  nlinarith

section tsum
variable (hM : ∀ i, 0 ≤ M i) (sM : Summable M)
include hM sM

lemma le_tsum_M (i : ι) : M i ≤ ∑' i, M i := sM.le_tsum i fun j _ => hM j

lemma summable_sq : Summable fun i => M i ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (sM.mul_left (∑' i, M i))
  have := le_tsum_M hM sM i
  nlinarith [hM i]

lemma tendsto_pairs : Tendsto (fun s : Finset ι => (∑ i ∈ s, M i) ^ 2 - ∑ i ∈ s, M i ^ 2) atTop
    (𝓝 ((∑' i, M i) ^ 2 - ∑' i, M i ^ 2)) :=
  (sM.hasSum.pow 2).sub (summable_sq hM sM).hasSum

lemma pairs_nonneg : 0 ≤ (∑' i, M i) ^ 2 - ∑' i, M i ^ 2 := by
  refine ge_of_tendsto' (tendsto_pairs hM sM) fun s => ?_
  exact (pairs_finset (m := ∑' i, M i) hM (le_tsum_M hM sM) s).2

lemma pairs_tsum {m : ℝ} (hm : ∀ i, M i ≤ m) :
    2 * m * (∑' i, M i - m) ≤ (∑' i, M i) ^ 2 - ∑' i, M i ^ 2 := by
  have h1 : Tendsto (fun s : Finset ι => 2 * m * (∑ i ∈ s, M i - m)) atTop
      (𝓝 (2 * m * (∑' i, M i - m))) := (sM.hasSum.sub_const m).const_mul _
  exact le_of_tendsto_of_tendsto' h1 (tendsto_pairs hM sM) fun s => (pairs_finset hM hm s).1

lemma single_tsum (i₀ : ι) :
    2 * M i₀ * (∑' i, M i - M i₀) ≤ (∑' i, M i) ^ 2 - ∑' i, M i ^ 2 := by
  have h1 : Tendsto (fun s : Finset ι => 2 * M i₀ * (∑ i ∈ s, M i - M i₀)) atTop
      (𝓝 (2 * M i₀ * (∑' i, M i - M i₀))) := (sM.hasSum.sub_const _).const_mul _
  refine le_of_tendsto_of_tendsto h1 (tendsto_pairs hM sM) ?_
  filter_upwards [eventually_ge_atTop {i₀}] with s hs
  exact single_finset hM i₀ s (hs (Finset.mem_singleton_self _))

lemma others_zero {i₀ : ι} (h : ∑' i, M i ≤ M i₀) : ∀ j, j ≠ i₀ → M j = 0 := by
  classical
  intro j hj
  have h1 := sM.sum_le_tsum {i₀, j} (fun i _ => hM i)
  rw [Finset.sum_pair hj.symm] at h1
  linarith [hM j]

/-- The case `r < 16/141` of Section 6. -/
theorem case_a {δ κ e : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (he : e < 0) (sE : Summable E)
    (h1 : ∀ i, e ≤ E i) (h2 : ∀ i, -δ * M i ≤ E i) (hk : δ ^ 2 < 2 * κ * (-e)) :
    e ≤ ∑' i, E i + κ * ((∑' i, M i) ^ 2 - ∑' i, M i ^ 2) ∧
    (∑' i, E i + κ * ((∑' i, M i) ^ 2 - ∑' i, M i ^ 2) = e →
      ∃ i₀, (∀ j, j ≠ i₀ → M j = 0) ∧ E i₀ = e) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = -e / δ := ⟨_, rfl⟩
  have hme : m * δ = -e := by rw [hm]; field_simp
  have hm0 : 0 < m := by rw [hm]; exact div_pos (by linarith) hδ
  have hmk : δ < 2 * κ * m := by
    have : δ * δ < 2 * κ * m * δ := by nlinarith
    exact lt_of_mul_lt_mul_right this hδ.le
  have hS : 0 ≤ ∑' i, M i := tsum_nonneg hM
  have hE : -δ * ∑' i, M i ≤ ∑' i, E i := by
    rw [← tsum_mul_left]; exact (sM.mul_left _).tsum_le_tsum h2 sE
  by_cases hc : ∃ i₀, m ≤ M i₀
  · obtain ⟨i₀, hi⟩ := hc
    have k1 := single_tsum hM sM i₀
    have k2 : M i₀ ≤ ∑' i, M i := le_tsum_M hM sM i₀
    have k3 : E i₀ - δ * (∑' i, M i - M i₀) ≤ ∑' i, E i := by
      have a1 : 0 ≤ ∑' i, (E i + δ * M i) - (E i₀ + δ * M i₀) := by
        have := (sE.add (sM.mul_left δ)).le_tsum i₀ (fun j _ => by have := h2 j; linarith)
        linarith
      rw [sE.tsum_add (sM.mul_left δ), tsum_mul_left] at a1
      linarith
    have k4 : 0 ≤ (2 * κ * M i₀ - δ) * (∑' i, M i - M i₀) := by
      apply mul_nonneg _ (by linarith)
      nlinarith
    have k5 := h1 i₀
    have k6 := mul_le_mul_of_nonneg_left k1 hκ.le
    refine ⟨by linarith, fun h => ⟨i₀, ?_, by linarith⟩⟩
    apply others_zero hM sM
    by_contra hlt
    push Not at hlt
    have : 0 < (2 * κ * M i₀ - δ) * (∑' i, M i - M i₀) := by
      apply mul_pos _ (by linarith)
      nlinarith
    linarith
  · push Not at hc
    have strict : e < ∑' i, E i + κ * ((∑' i, M i) ^ 2 - ∑' i, M i ^ 2) := by
      have k0 := mul_nonneg hκ.le (pairs_nonneg hM sM)
      rcases lt_trichotomy (∑' i, M i) m with h | h | h
      · nlinarith
      · -- some mass is positive
        obtain ⟨i₀, hi⟩ : ∃ i, 0 < M i := by
          by_contra hz
          push Not at hz
          have : ∑' i, M i = 0 := by
            rw [show M = fun _ => 0 from funext fun i => le_antisymm (hz i) (hM i)]; simp
          linarith
        have k1 := single_tsum hM sM i₀
        have k2 : 0 < 2 * M i₀ * (∑' i, M i - M i₀) := by
          have := hc i₀
          rw [h]; apply mul_pos <;> linarith
        have k3 : 0 < κ * ((∑' i, M i) ^ 2 - ∑' i, M i ^ 2) := mul_pos hκ (by linarith)
        rw [h] at hE k3
        rw [h]
        nlinarith
      · have k1 := mul_le_mul_of_nonneg_left (pairs_tsum hM sM fun i => (hc i).le) hκ.le
        have k2 : 0 < (2 * κ * m - δ) * (∑' i, M i - m) := mul_pos (by linarith) (by linarith)
        nlinarith
    exact ⟨strict.le, fun h => absurd h strict.ne'⟩

/-- The case `r = 16/141`. -/
theorem case_b {κ : ℝ} (hκ : 0 < κ) (sE : Summable E) (h1 : ∀ i, 0 ≤ E i) :
    0 ≤ ∑' i, E i + κ * ((∑' i, M i) ^ 2 - ∑' i, M i ^ 2) ∧
    (∑' i, E i + κ * ((∑' i, M i) ^ 2 - ∑' i, M i ^ 2) = 0 →
      (∀ i, E i = 0) ∧ ((∀ i, M i = 0) ∨ ∃ i₀, ∀ j, j ≠ i₀ → M j = 0)) := by
  have k0 := mul_nonneg hκ.le (pairs_nonneg hM sM)
  have k1 : 0 ≤ ∑' i, E i := tsum_nonneg h1
  refine ⟨by linarith, fun h => ?_⟩
  have hE : ∑' i, E i = 0 := by linarith
  have hP : (∑' i, M i) ^ 2 - ∑' i, M i ^ 2 = 0 := by
    have : κ * ((∑' i, M i) ^ 2 - ∑' i, M i ^ 2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hκ.ne'
  refine ⟨fun i => ?_, ?_⟩
  · have := sE.le_tsum i fun j _ => h1 j
    linarith [h1 i]
  · by_cases hz : ∃ i, 0 < M i
    · obtain ⟨i₀, hi⟩ := hz
      right
      refine ⟨i₀, others_zero hM sM ?_⟩
      have := single_tsum hM sM i₀
      rw [hP] at this
      by_contra hlt
      push Not at hlt
      have : 0 < 2 * M i₀ * (∑' i, M i - M i₀) := mul_pos (by linarith) (by linarith)
      linarith
    · push Not at hz
      left; exact fun i => le_antisymm (hz i) (hM i)

end tsum

/-- The numerical inequality `δ² < 2κ(-e)`, `κ = 17/20`, along `r = 12t - 282t²`,
`4/141 < t ≤ 5/141` (at the endpoint: `715716 < 719100`). -/
lemma key_ineq {t : ℝ} (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) :
    (16 / 141 - (12 * t - 282 * t ^ 2)) ^ 2 < 2 * (17 / 20) * (-(t ^ 3 * (96 - 3384 * t))) := by
  obtain ⟨v, rfl⟩ : ∃ v, t = (4 + v) / 141 := ⟨141 * t - 4, by ring⟩
  have hv0 : 0 < v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have h2 : v ^ 2 ≤ 1 := by nlinarith
  have h3 : v ^ 3 ≤ 1 := by nlinarith [mul_nonneg hv0.le hv0.le]
  have e : 2 * (17 / 20) * (-(((4 + v) / 141) ^ 3 * (96 - 3384 * ((4 + v) / 141)))) -
      (16 / 141 - (12 * ((4 + v) / 141) - 282 * ((4 + v) / 141) ^ 2)) ^ 2 =
      v / 141 ^ 4 * (3684 / 1 * 100 - 2208 / 10 - 419616 / 10 * v - 2490624 / 10 * v ^ 2
        - 737712 / 10 * v ^ 3) := by ring
  have : 0 < v / 141 ^ 4 * (3684 / 1 * 100 - 2208 / 10 - 419616 / 10 * v - 2490624 / 10 * v ^ 2
        - 737712 / 10 * v ^ 3) := by
    apply mul_pos (by positivity); linarith
  linarith

end Dodecagonal.Scalar
