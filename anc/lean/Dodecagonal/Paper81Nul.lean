import Dodecagonal.TensorTr
import Dodecagonal.PtBound

/-! # Functionals that vanish on the circles, Hölder version -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap ENNReal

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
/-- the `Lᵖ` size of the shell defects -/
noncomputable def Ed (e : ℝ) (a b : smAlg Ω) : ℝ := np P (ENNReal.ofReal (1 / e)) (shellOp P 1 a) + np P (ENNReal.ofReal (1 / e)) (shellOp P rr b)
/-- the `Lᵖ` size of the fields -/
noncomputable def Es (e : ℝ) (a b : smAlg Ω) : ℝ := np P (ENNReal.ofReal (1 / e)) a + np P (ENNReal.ofReal (1 / e)) b
lemma Ed_nonneg (e : ℝ) (a b : smAlg Ω) : 0 ≤ Ed P e a b := add_nonneg (np_nonneg _ _) (np_nonneg _ _)
lemma Es_nonneg (e : ℝ) (a b : smAlg Ω) : 0 ≤ Es P e a b := add_nonneg (np_nonneg _ _) (np_nonneg _ _)
variable {P}
lemma ed_le (e : ℝ) (t : Bool) (a b : smAlg Ω) : np P (ENNReal.ofReal (1 / e)) (shellOp P (rsq t) (cond t b a)) ≤ Ed P e a b := by
  cases t
  · rw [rsq_f, cond_false, Ed]; exact le_add_of_nonneg_right (np_nonneg _ _)
  · rw [rsq_t, cond_true, Ed]; exact le_add_of_nonneg_left (np_nonneg _ _)
lemma es_le (e : ℝ) (t : Bool) (a b : smAlg Ω) : np P (ENNReal.ofReal (1 / e)) (cond t b a) ≤ Es P e a b := by
  cases t
  · rw [cond_false, Es]; exact le_add_of_nonneg_right (np_nonneg _ _)
  · rw [cond_true, Es]; exact le_add_of_nonneg_left (np_nonneg _ _)
lemma Nn_le {n : ℕ} (e₀ e₁ : ℝ) (ty : Fin n → Bool) (a b : smAlg Ω) (i : Fin n) :
    Nn P e₀ e₁ (fun i => rsq (ty i)) (fun i => cond (ty i) b a) i ≤ Ed P e₀ a b * Es P e₁ a b ^ (n - 1) := by
  rw [Nn]
  refine mul_le_mul (ed_le _ _ _ _) ?_ (Finset.prod_nonneg fun _ _ => np_nonneg _ _) (Ed_nonneg _ _ _ _)
  refine (Finset.prod_le_prod₀ (g := fun _ => Es P e₁ a b) (fun _ _ => np_nonneg _ _) fun l _ => es_le _ _ _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
lemma Nn_sum_le {n : ℕ} (e₀ e₁ : ℝ) (ty : Fin n → Bool) (a b : smAlg Ω) :
    ∑ i, Nn P e₀ e₁ (fun i => rsq (ty i)) (fun i => cond (ty i) b a) i ≤ n * (Ed P e₀ a b * Es P e₁ a b ^ (n - 1)) :=
  (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => Nn_le e₀ e₁ ty a b i).trans_eq (by simp)
end

/-- **functionals of `n` factors that vanish on the circles** -/
theorem NulN.est {n : ℕ} {Φ : Fnl.{u}} (h : NulN n Φ) {e₀ e₁ : ℝ} (h0 : 0 < e₀) (h0' : e₀ ≤ 1) (h1 : 0 < e₁) (h1' : e₁ ≤ 1) (hs : e₀ + (n - 1) * e₁ = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (a b : smAlg Ω), Near2 a b → ‖Φ (smAlg Ω) (fieldTr P) a b‖ ≤ K * (Ed P e₀ a b * Es P e₁ a b ^ (n - 1)) := by
  induction h with
  | @form ty m hm =>
    obtain ⟨K, hK, h⟩ := ideal_est2.{u} h0 h0' h1 h1' (by simpa using hs) (fun i => cond (ty i) cutr cut1) hm
    refine ⟨K * n, by positivity, fun Ω _ _ _ P _ _ a b hn => ?_⟩
    refine (h Ω P (fun i => cond (ty i) b a) fun i => ?_).trans ?_
    · cases ty i; exacts [hn.pa, hn.pb]
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (Nn_sum_le e₀ e₁ ty a b) hK
  | add _ _ ih1 ih2 =>
    obtain ⟨K1, h1, e1⟩ := ih1
    obtain ⟨K2, h2, e2⟩ := ih2
    refine ⟨K1 + K2, by positivity, fun Ω _ _ _ P _ _ a b hn => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (e1 Ω P a b hn) (e2 Ω P a b hn))
  | smul c _ ih =>
    obtain ⟨K1, h1, e1⟩ := ih
    refine ⟨‖c‖ * K1, by positivity, fun Ω _ _ _ P _ _ a b hn => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (e1 Ω P a b hn) (norm_nonneg _)

section
open DiffTr
variable {L T : ℝ} (Ce : Cert L T)

/-- the quartic part of `L Σ_t` with the polynomial cut-off -/
noncomputable def Cert.Q4 {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A) (a b : A) : ℂ :=
  δ.BF Ce.p1 Ce.k1 Ce.c Ce.M Ce.κ1 1 1 a a a a + δ.BF Ce.pq Ce.kq Ce.c Ce.M Ce.κq (1 / rr) (1 / rr) b b b b + 2 * δ.BF Ce.pC Ce.km Ce.c Ce.M Ce.κm 1 (1 / rr) a a b b
    + 4 * δ.bl Ce.pA (a * a) (a * b) + 4 * δ.bl Ce.pB (b * b) (b * a) + 4 * δ.bl Ce.pS (a * b) (a * b) - δ.bl Ce.pδ (δ.jj a b) (δ.jj a b)

/-- the quartic parts agree on the circles -/
theorem Cert.nul_Q4 : NulN.{u} 4 (fun _ _ _ δ a b => Ce.Q4 δ a b - T / 3 * δ.tr ((a + b) * (a + b) * (a + b) * (a + b))) := by
  refine (((((nul_aaaa.{u} Ce).smul (1 / 3)).add ((nul_bbbb.{u} Ce).smul (1 / 3))).add ((nul_aaab.{u} Ce).smul (4 / 3))).add ((nul_bbba.{u} Ce).smul (4 / 3))).add ((nul_aabb.{u} Ce).smul 2) |>.congr fun A _ _ δ a b => ?_
  have e : (a + b) * (a + b) * (a + b) * (a + b) = a * a * a * a + (4 : ℂ) • (a * a * a * b) + (6 : ℂ) • (a * a * b * b) + (4 : ℂ) • (b * b * b * a) + b * b * b * b := by
    simp only [Algebra.smul_def, map_ofNat]; ring
  rw [e]; simp only [map_add, map_smul, smul_eq_mul, Cert.Q4]; ring

/-- the cubic part of `Σ_t` -/
noncomputable def C3 {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A) (X1 Xq : Fin 3 → Polynomial ℝ) (a b : A) : ℂ :=
  δ.bl (X1 0) a (a * a) + δ.bl (X1 1) a (b * b) + 2 * δ.bl (X1 2) a (a * b) + δ.bl (Xq 0) b (a * a) + δ.bl (Xq 1) b (b * b) + 2 * δ.bl (Xq 2) b (a * b)

theorem nul_C3 {X1 Xq : Fin 3 → Polynomial ℝ} {β γ : ℝ} (h1 : (fun i => (X1 i).eval 1) = ![-(1 / 2), -(3 / 2) - 2 * γ, β]) (hq : (fun i => (Xq i).eval rr) = ![-(3 / 2) - 2 * β, -(1 / 2), γ]) :
    NulN.{u} 3 (fun _ _ _ δ a b => 2 * C3 δ X1 Xq a b + δ.tr ((a + b) * (a + b) * (a + b))) := by
  have e10 : (X1 0).eval 1 = -(1 / 2) := congrFun h1 0
  have e11 : (X1 1).eval 1 = -(3 / 2) - 2 * γ := congrFun h1 1
  have e12 : (X1 2).eval 1 = β := congrFun h1 2
  have eq0 : (Xq 0).eval rr = -(3 / 2) - 2 * β := congrFun hq 0
  have eq1 : (Xq 1).eval rr = -(1 / 2) := congrFun hq 1
  have eq2 : (Xq 2).eval rr = γ := congrFun hq 2
  refine ((((((nul3.{u} false false false (X1 0)).smul 2).add ((nul3.{u} false true true (X1 1)).smul 2)).add ((nul3.{u} false false true (X1 2)).smul 4)).add ((nul3.{u} true false false (Xq 0)).smul 2)).add ((nul3.{u} true true true (Xq 1)).smul 2)).add ((nul3.{u} true false true (Xq 2)).smul 4) |>.congr fun A _ _ δ a b => ?_
  simp only [rsq_f, rsq_t, e10, e11, e12, eq0, eq1, eq2, cond_true, cond_false, C3]
  have c1 : b * a * a = a * a * b := by ring
  have c2 : b * a * b = a * b * b := by ring
  have e : (a + b) * (a + b) * (a + b) = a * a * a + (3 : ℂ) • (a * a * b) + (3 : ℂ) • (a * b * b) + b * b * b := by
    simp only [Algebra.smul_def, map_ofNat]; ring
  rw [c1, c2, e]; simp only [map_add, map_smul, smul_eq_mul]; push_cast; ring
end
end Dodecagonal
