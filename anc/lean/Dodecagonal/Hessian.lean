import Dodecagonal.HessData

/-! # Remark 5.3: the Hessian of `P_t` on one star at the dodecagonal field -/

namespace Dodecagonal.OneStar
open Finset Complex Matrix

/-! ### Second-order jets -/
/-- `g` has value `a`, first derivative `b` and second derivative `c` at `0` -/
def Jet (g : ℝ → ℂ) (a b c : ℂ) : Prop := ∃ g' : ℝ → ℂ, (∀ s, HasDerivAt g (g' s) s) ∧ g 0 = a ∧ g' 0 = b ∧ HasDerivAt g' c 0

lemma Jet.const (a : ℂ) : Jet (fun _ => a) a 0 0 := ⟨fun _ => 0, fun s => hasDerivAt_const s a, rfl, rfl, hasDerivAt_const _ _⟩
lemma Jet.congr {g : ℝ → ℂ} {a b c a' b' c' : ℂ} (h : Jet g a b c) (h1 : a = a') (h2 : b = b') (h3 : c = c') : Jet g a' b' c' := by subst h1 h2 h3; exact h
lemma Jet.add {g h : ℝ → ℂ} {a b c a' b' c' : ℂ} (hg : Jet g a b c) (hh : Jet h a' b' c') : Jet (fun s => g s + h s) (a + a') (b + b') (c + c') := by
  obtain ⟨g', g1, g2, g3, g4⟩ := hg
  obtain ⟨h', h1, h2, h3, h4⟩ := hh
  exact ⟨fun s => g' s + h' s, fun s => (g1 s).add (h1 s), by simp only [g2, h2], by simp only [g3, h3], g4.add h4⟩
lemma Jet.mul {g h : ℝ → ℂ} {a b c a' b' c' : ℂ} (hg : Jet g a b c) (hh : Jet h a' b' c') : Jet (fun s => g s * h s) (a * a') (b * a' + a * b') (c * a' + 2 * (b * b') + a * c') := by
  obtain ⟨g', g1, g2, g3, g4⟩ := hg
  obtain ⟨h', h1, h2, h3, h4⟩ := hh
  refine ⟨fun s => g' s * h s + g s * h' s, fun s => (g1 s).mul (h1 s), by simp only [g2, h2], by simp only [g2, h2, g3, h3], ?_⟩
  have e := (g4.mul (h1 0)).add ((g1 0).mul h4)
  rw [g2, h2, g3, h3] at e
  refine e.congr_deriv ?_
  ring
lemma Jet.sum {ι : Type*} (S : Finset ι) {g : ι → ℝ → ℂ} {a b c : ι → ℂ} (h : ∀ i ∈ S, Jet (g i) (a i) (b i) (c i)) : Jet (fun s => ∑ i ∈ S, g i s) (∑ i ∈ S, a i) (∑ i ∈ S, b i) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Jet.const 0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma Jet.ite {p : Prop} [Decidable p] {g : ℝ → ℂ} {a b c : ℂ} (h : Jet g a b c) : Jet (fun s => if p then g s else 0) (if p then a else 0) (if p then b else 0) (if p then c else 0) := by
  split_ifs
  · exact h
  · exact Jet.const 0
lemma Jet.re {g : ℝ → ℂ} {a b c : ℂ} (h : Jet g a b c) : deriv (fun s => (g s).re) 0 = b.re ∧ deriv (deriv fun s => (g s).re) 0 = c.re := by
  obtain ⟨g', g1, g2, g3, g4⟩ := h
  have k : ∀ s, HasDerivAt (fun s => (g s).re) (g' s).re s := fun s => Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (g1 s)
  have k2 : deriv (fun s => (g s).re) = fun s => (g' s).re := funext fun s => (k s).deriv
  rw [k2]
  exact ⟨by simp only [g3], (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) g4).deriv⟩

/-- jets of products of factors `(1 + s r) exp (i s u)` -/
def Jz (g : ℝ → ℂ) (z p : ℂ) : Prop := Jet g 1 z (z ^ 2 - p)
lemma Jz.mul {g h : ℝ → ℂ} {z p w p' : ℂ} (hg : Jz g z p) (hh : Jz h w p') : Jz (fun s => g s * h s) (z + w) (p + p') :=
  (Jet.mul hg hh).congr (by ring) (by ring) (by ring)
lemma Jz.base (r u : ℝ) : Jz (fun s => (1 + ((s * r : ℝ) : ℂ)) * cexp (I * ((s * u : ℝ) : ℂ))) (r + I * u) ((r ^ 2 : ℝ) : ℂ) := by
  have h1 : Jet (fun s : ℝ => 1 + ((s * r : ℝ) : ℂ)) 1 r 0 := by
    refine ⟨fun _ => r, fun s => ?_, by simp, rfl, hasDerivAt_const _ _⟩
    have h := ((hasDerivAt_id s).mul_const r).ofReal_comp.const_add 1
    simpa using h
  have h2 : Jet (fun s : ℝ => cexp (I * ((s * u : ℝ) : ℂ))) 1 (I * u) ((I * u) ^ 2) := by
    have k : ∀ s : ℝ, HasDerivAt (fun s : ℝ => cexp (I * ((s * u : ℝ) : ℂ))) (cexp (I * ((s * u : ℝ) : ℂ)) * (I * u)) s := fun s => by
      have h := (((hasDerivAt_id s).mul_const u).ofReal_comp.const_mul I).cexp
      simpa using h
    refine ⟨fun s => cexp (I * ((s * u : ℝ) : ℂ)) * (I * u), k, by simp, by simp, ?_⟩
    have h := (k 0).mul_const (I * u)
    refine h.congr_deriv ?_
    simp; ring
  exact (h1.mul h2).congr (by ring) (by ring) (by push_cast; ring)

/-! ### Zero-sum sums -/
noncomputable def S3 (F : Fin 24 → Fin 24 → Fin 24 → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, if Dvec i + Dvec j + Dvec k = 0 then F i j k else 0
noncomputable def S4 (F : Fin 24 → Fin 24 → Fin 24 → Fin 24 → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, if Dvec i + Dvec j + Dvec k + Dvec l = 0 then F i j k l else 0

lemma S3_add (F G : Fin 24 → Fin 24 → Fin 24 → ℝ) : S3 (fun i j k => F i j k + G i j k) = S3 F + S3 G := by
  simp only [S3, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
lemma S3_mul (c : ℝ) (F : Fin 24 → Fin 24 → Fin 24 → ℝ) : S3 (fun i j k => c * F i j k) = c * S3 F := by
  simp only [S3, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
lemma S3_neg (F : Fin 24 → Fin 24 → Fin 24 → ℝ) : S3 (fun i j k => -F i j k) = -S3 F := by
  rw [← neg_one_mul, ← S3_mul]; simp only [neg_one_mul]
lemma S3_12 (F : Fin 24 → Fin 24 → Fin 24 → ℝ) : S3 (fun i j k => F j i k) = S3 F := by
  rw [S3, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [add_comm (Dvec j)]
lemma S3_23 (F : Fin 24 → Fin 24 → Fin 24 → ℝ) : S3 (fun i j k => F i k j) = S3 F := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [add_right_comm]
lemma S4_add (F G : Fin 24 → Fin 24 → Fin 24 → Fin 24 → ℝ) : S4 (fun i j k l => F i j k l + G i j k l) = S4 F + S4 G := by
  simp only [S4, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> simp
lemma S4_mul (c : ℝ) (F : Fin 24 → Fin 24 → Fin 24 → Fin 24 → ℝ) : S4 (fun i j k l => c * F i j k l) = c * S4 F := by
  simp only [S4, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> simp
lemma S4_neg (F : Fin 24 → Fin 24 → Fin 24 → Fin 24 → ℝ) : S4 (fun i j k l => -F i j k l) = -S4 F := by
  rw [← neg_one_mul, ← S4_mul]; simp only [neg_one_mul]
lemma S4_12 (F : Fin 24 → Fin 24 → Fin 24 → Fin 24 → ℝ) : S4 (fun i j k l => F j i k l) = S4 F := by
  rw [S4, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [add_comm (Dvec j)]
lemma S4_23 (F : Fin 24 → Fin 24 → Fin 24 → Fin 24 → ℝ) : S4 (fun i j k l => F i k j l) = S4 F := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [add_right_comm (Dvec i)]
lemma S4_34 (F : Fin 24 → Fin 24 → Fin 24 → Fin 24 → ℝ) : S4 (fun i j k l => F i j l k) = S4 F := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [add_right_comm (Dvec i + Dvec j)]

lemma S3_two (G : Fin 24 → Fin 24 → ℝ) : S3 (fun i j _ => G i j) = ∑ i, ∑ j, (tc3 i j : ℝ) * G i j := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← cc3_eq, cc3]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
lemma S4_two (G : Fin 24 → Fin 24 → ℝ) : S4 (fun i j _ _ => G i j) = ∑ i, ∑ j, (tc4 i j : ℝ) * G i j := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← cc4_eq, cc4]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp
lemma S3_one (g : Fin 24 → ℝ) : S3 (fun i _ _ => g i) = 8 * ∑ i, g i := by
  rw [S3_two fun i _ => g i, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul]; congr 1; exact_mod_cast row3 i
lemma S4_one (g : Fin 24 → ℝ) : S4 (fun i _ _ _ => g i) = 141 * ∑ i, g i := by
  rw [S4_two fun i _ => g i, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul]; congr 1; exact_mod_cast row4 i

lemma S3_sq (g : Fin 24 → ℝ) : S3 (fun i j k => (g i + g j + g k) ^ 2) = 24 * ∑ i, g i ^ 2 + 6 * ∑ i, ∑ j, (tc3 i j : ℝ) * (g i * g j) := by
  have h1 : S3 (fun _ j _ => g j ^ 2) = S3 (fun i _ _ => g i ^ 2) := S3_12 fun i _ _ => g i ^ 2
  have h2 : S3 (fun _ _ k => g k ^ 2) = S3 (fun _ j _ => g j ^ 2) := S3_23 fun _ j _ => g j ^ 2
  have h3 : S3 (fun i _ k => g i * g k) = S3 (fun i j _ => g i * g j) := S3_23 fun i j _ => g i * g j
  have h4 : S3 (fun _ j k => g j * g k) = S3 (fun i _ k => g i * g k) := S3_12 fun i _ k => g i * g k
  have e : (fun i j k => (g i + g j + g k) ^ 2) = fun i j k => ((g i ^ 2 + g j ^ 2) + g k ^ 2) + 2 * ((g i * g j + g i * g k) + g j * g k) := by funext i j k; ring
  rw [e, S3_add, S3_add, S3_add, S3_mul, S3_add, S3_add, h2, h1, h4, h3, S3_one, S3_two]; ring
lemma S4_sq (g : Fin 24 → ℝ) : S4 (fun i j k l => (g i + g j + g k + g l) ^ 2) = 564 * ∑ i, g i ^ 2 + 12 * ∑ i, ∑ j, (tc4 i j : ℝ) * (g i * g j) := by
  have h1 : S4 (fun _ j _ _ => g j ^ 2) = S4 (fun i _ _ _ => g i ^ 2) := S4_12 fun i _ _ _ => g i ^ 2
  have h2 : S4 (fun _ _ k _ => g k ^ 2) = S4 (fun _ j _ _ => g j ^ 2) := S4_23 fun _ j _ _ => g j ^ 2
  have h3 : S4 (fun _ _ _ l => g l ^ 2) = S4 (fun _ _ k _ => g k ^ 2) := S4_34 fun _ _ k _ => g k ^ 2
  have h4 : S4 (fun i _ k _ => g i * g k) = S4 (fun i j _ _ => g i * g j) := S4_23 fun i j _ _ => g i * g j
  have h5 : S4 (fun i _ _ l => g i * g l) = S4 (fun i _ k _ => g i * g k) := S4_34 fun i _ k _ => g i * g k
  have h6 : S4 (fun _ j k _ => g j * g k) = S4 (fun i _ k _ => g i * g k) := S4_12 fun i _ k _ => g i * g k
  have h7 : S4 (fun _ j _ l => g j * g l) = S4 (fun i _ _ l => g i * g l) := S4_12 fun i _ _ l => g i * g l
  have h8 : S4 (fun _ _ k l => g k * g l) = S4 (fun _ j _ l => g j * g l) := S4_23 fun _ j _ l => g j * g l
  have e : (fun i j k l => (g i + g j + g k + g l) ^ 2) = fun i j k l => (((g i ^ 2 + g j ^ 2) + g k ^ 2) + g l ^ 2)
      + 2 * ((((g i * g j + g i * g k) + g i * g l) + (g j * g k + g j * g l)) + g k * g l) := by funext i j k l; ring
  rw [e, S4_add, S4_add, S4_add, S4_add, S4_mul, S4_add, S4_add, S4_add, S4_add, S4_add, h8, h7, h6, h5, h4, h3, h2, h1, S4_one, S4_two]; ring
lemma S3_diag (g : Fin 24 → ℝ) : S3 (fun i j k => g i + g j + g k) = 24 * ∑ i, g i := by
  have h1 : S3 (fun _ j _ => g j) = S3 (fun i _ _ => g i) := S3_12 fun i _ _ => g i
  have h2 : S3 (fun _ _ k => g k) = S3 (fun _ j _ => g j) := S3_23 fun _ j _ => g j
  rw [S3_add, S3_add, h2, h1, S3_one]; ring
lemma S4_diag (g : Fin 24 → ℝ) : S4 (fun i j k l => g i + g j + g k + g l) = 564 * ∑ i, g i := by
  have h1 : S4 (fun _ j _ _ => g j) = S4 (fun i _ _ _ => g i) := S4_12 fun i _ _ _ => g i
  have h2 : S4 (fun _ _ k _ => g k) = S4 (fun _ j _ _ => g j) := S4_23 fun _ j _ _ => g j
  have h3 : S4 (fun _ _ _ l => g l) = S4 (fun _ _ k _ => g k) := S4_34 fun _ _ k _ => g k
  rw [S4_add, S4_add, S4_add, h3, h2, h1, S4_one]; ring

/-! ### The Hessian -/
/-- the amplitudes `a_d = (1 + ρ_d) exp (i θ_d)`, `a_{-d} = conj a_d`, one pair `(ρ_d, θ_d)` for each of the 12 pairs `±d` -/
noncomputable def amp (ρ θ : Fin 12 → ℝ) (i : Fin 24) : ℂ := (1 + (ρ (ix i) : ℂ)) * cexp (I * ((sg i * θ (ix i) : ℝ) : ℂ))

lemma amp_neg (ρ θ : Fin 12 → ℝ) (i : Fin 24) : amp ρ θ (negI i) = (starRingEnd ℂ) (amp ρ θ i) := by
  rw [amp, amp, ix_neg, sg_neg, map_mul, ← Complex.exp_conj]
  simp

/-- the amplitude block of the Hessian -/
noncomputable def HA (t : ℝ) : Matrix (Fin 12) (Fin 12) ℝ := Matrix.of fun a b => (if a = b then 48 - 1128 * t else 0) - 6 * (tC3 a b : ℝ) + 12 * t * (tC4 a b : ℝ)
/-- the phase block of the Hessian -/
noncomputable def HP (t : ℝ) : Matrix (Fin 12) (Fin 12) ℝ := Matrix.of fun a b => (if a = b then 48 - 1128 * t else 0) + 6 * (tD3 a b : ℝ) - 12 * t * (tD4 a b : ℝ)

lemma quad_form (M : Fin 12 → Fin 12 → ℝ) (x : Fin 12 → ℝ) : x ⬝ᵥ (Matrix.of M *ᵥ x) = ∑ a, ∑ b, M a b * (x a * x b) := by
  simp only [dotProduct, mulVec, Matrix.of_apply, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem hess_jet (t : ℝ) (ρ θ : Fin 12 → ℝ) :
    deriv (fun s : ℝ => Pt t (amp (s • ρ) (s • θ))) 0 = 0 ∧
    deriv (deriv fun s : ℝ => Pt t (amp (s • ρ) (s • θ))) 0 = ρ ⬝ᵥ (HA t *ᵥ ρ) + θ ⬝ᵥ (HP t *ᵥ θ) := by
  set r : Fin 24 → ℝ := fun i => ρ (ix i) with hr
  set u : Fin 24 → ℝ := fun i => sg i * θ (ix i) with hu
  obtain ⟨z, z1, hb⟩ : ∃ z : Fin 24 → ℂ, (∀ i, (z i).re = r i ∧ (z i).im = u i) ∧ ∀ i, Jz (fun s => amp (s • ρ) (s • θ) i) (z i) ((r i ^ 2 : ℝ) : ℂ) := by
    refine ⟨fun i => r i + I * u i, fun i => by simp, fun i => ?_⟩
    have h := Jz.base (r i) (u i)
    refine cast ?_ h
    congr 1
    funext s
    rw [amp, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 4
    simp only [hu]; ring
  have j2 := Jet.sum (S := (univ : Finset (Fin 24))) fun i _ => (hb (negI i)).mul (hb i)
  have j3 := Jet.sum (S := (univ : Finset (Fin 24))) fun i _ => Jet.sum (S := (univ : Finset (Fin 24))) fun j _ => Jet.sum (S := (univ : Finset (Fin 24))) fun k _ =>
    Jet.ite (p := Dvec i + Dvec j + Dvec k = 0) (((hb i).mul (hb j)).mul (hb k))
  have j4 := Jet.sum (S := (univ : Finset (Fin 24))) fun i _ => Jet.sum (S := (univ : Finset (Fin 24))) fun j _ => Jet.sum (S := (univ : Finset (Fin 24))) fun k _ =>
    Jet.sum (S := (univ : Finset (Fin 24))) fun l _ => Jet.ite (p := Dvec i + Dvec j + Dvec k + Dvec l = 0) ((((hb i).mul (hb j)).mul (hb k)).mul (hb l))
  have J := ((((Jet.const ((12 - 282 * t : ℝ) : ℂ)).mul j2).add ((Jet.const (-1)).mul j3)).add ((Jet.const (t : ℂ)).mul j4)).add (Jet.const ((3384 * t - 96 : ℝ) : ℂ))
  have K := J.re
  have eF : (fun s : ℝ => Pt t (amp (s • ρ) (s • θ))) = fun s : ℝ => (((12 - 282 * t : ℝ) : ℂ) * (∑ i, amp (s • ρ) (s • θ) (negI i) * amp (s • ρ) (s • θ) i)
      + (-1) * (∑ i, ∑ j, ∑ k, if Dvec i + Dvec j + Dvec k = 0 then amp (s • ρ) (s • θ) i * amp (s • ρ) (s • θ) j * amp (s • ρ) (s • θ) k else 0)
      + (t : ℂ) * (∑ i, ∑ j, ∑ k, ∑ l, if Dvec i + Dvec j + Dvec k + Dvec l = 0 then amp (s • ρ) (s • θ) i * amp (s • ρ) (s • θ) j * amp (s • ρ) (s • θ) k * amp (s • ρ) (s • θ) l else 0)
      + ((3384 * t - 96 : ℝ) : ℂ)).re := by
    funext s
    rw [neg_one_mul, ← sub_eq_add_neg]
    rfl
  rw [eF]
  -- real parts
  have r_neg : ∀ i, r (negI i) = r i := fun i => by simp only [hr, ix_neg]
  have u_neg : ∀ i, u (negI i) = -u i := fun i => by simp only [hu, ix_neg, sg_neg]; push_cast; ring
  refine ⟨K.1.trans ?_, K.2.trans ?_⟩
  · simp only [zero_mul, add_re, mul_re, ofReal_re, ofReal_im, neg_re, one_re, neg_im, one_im, re_sum, apply_ite Complex.re, zero_re, (z1 _).1, r_neg, add_zero, sub_zero, neg_zero]
    have e3 := S3_diag r
    have e4 := S4_diag r
    rw [S3] at e3
    rw [S4] at e4
    rw [e3, e4, sum_add_distrib]
    ring
  · have c2 : ∀ i, ((z (negI i) + z i) ^ 2 - (((r (negI i) ^ 2 : ℝ) : ℂ) + ((r i ^ 2 : ℝ) : ℂ))).re = 2 * r i ^ 2 := by
      intro i
      rw [sq, sub_re, mul_re]; simp only [add_re, add_im, ofReal_re, (z1 _).1, (z1 _).2, r_neg, u_neg]; ring
    have c3 : ∀ i j k, ((z i + z j + z k) ^ 2 - (((r i ^ 2 : ℝ) : ℂ) + ((r j ^ 2 : ℝ) : ℂ) + ((r k ^ 2 : ℝ) : ℂ))).re
        = (r i + r j + r k) ^ 2 + ((-1) * (u i + u j + u k) ^ 2 + (-1) * (r i ^ 2 + r j ^ 2 + r k ^ 2)) := by
      intro i j k
      rw [sq, sub_re, mul_re]; simp only [add_re, add_im, ofReal_re, (z1 _).1, (z1 _).2]; ring
    have c4 : ∀ i j k l, ((z i + z j + z k + z l) ^ 2 - (((r i ^ 2 : ℝ) : ℂ) + ((r j ^ 2 : ℝ) : ℂ) + ((r k ^ 2 : ℝ) : ℂ) + ((r l ^ 2 : ℝ) : ℂ))).re
        = (r i + r j + r k + r l) ^ 2 + ((-1) * (u i + u j + u k + u l) ^ 2 + (-1) * (r i ^ 2 + r j ^ 2 + r k ^ 2 + r l ^ 2)) := by
      intro i j k l
      rw [sq, sub_re, mul_re]; simp only [add_re, add_im, ofReal_re, (z1 _).1, (z1 _).2]; ring
    have e3 : (∑ i, ∑ j, ∑ k, if Dvec i + Dvec j + Dvec k = 0 then (r i + r j + r k) ^ 2 + (-(u i + u j + u k) ^ 2 + -(r i ^ 2 + r j ^ 2 + r k ^ 2)) else 0)
        = 6 * ∑ i, ∑ j, (tc3 i j : ℝ) * (r i * r j) - 24 * ∑ i, u i ^ 2 - 6 * ∑ i, ∑ j, (tc3 i j : ℝ) * (u i * u j) := by
      change S3 (fun i j k => (r i + r j + r k) ^ 2 + (-(u i + u j + u k) ^ 2 + -(r i ^ 2 + r j ^ 2 + r k ^ 2))) = _
      rw [S3_add, S3_add, S3_neg, S3_neg, S3_sq, S3_sq, S3_diag fun i => r i ^ 2]; ring
    have e4 : (∑ i, ∑ j, ∑ k, ∑ l, if Dvec i + Dvec j + Dvec k + Dvec l = 0 then (r i + r j + r k + r l) ^ 2 + (-(u i + u j + u k + u l) ^ 2 + -(r i ^ 2 + r j ^ 2 + r k ^ 2 + r l ^ 2)) else 0)
        = 12 * ∑ i, ∑ j, (tc4 i j : ℝ) * (r i * r j) - 564 * ∑ i, u i ^ 2 - 12 * ∑ i, ∑ j, (tc4 i j : ℝ) * (u i * u j) := by
      change S4 (fun i j k l => (r i + r j + r k + r l) ^ 2 + (-(u i + u j + u k + u l) ^ 2 + -(r i ^ 2 + r j ^ 2 + r k ^ 2 + r l ^ 2))) = _
      rw [S4_add, S4_add, S4_neg, S4_neg, S4_sq, S4_sq, S4_diag fun i => r i ^ 2]; ring
    simp only [zero_mul, mul_zero, zero_add, add_zero, add_re, re_ofReal_mul, neg_mul, one_mul, neg_re, re_sum, apply_ite Complex.re, zero_re, c2, c3, c4]
    rw [e3, e4]
    have d : ∀ (x : Fin 12 → ℝ) (c : ℝ), ∑ a, ∑ b, (if a = b then c else 0) * (x a * x b) = c * ∑ a, x a ^ 2 := by
      intro x c
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul]) (fun h => absurd (mem_univ a) h), if_pos rfl]; ring
    have r2 : ∑ i, r i ^ 2 = 2 * ∑ a, ρ a ^ 2 := by
      rw [sum_pm, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [hr, ix_ep, ix_em]; ring
    have u2 : ∑ i, u i ^ 2 = 2 * ∑ a, θ a ^ 2 := by
      rw [sum_pm, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [hu, ix_ep, ix_em, sg_ep, sg_em]; push_cast; ring
    have fr : ∀ (c : Fin 24 → Fin 24 → ℤ) (M : Fin 12 → Fin 12 → ℤ), (∀ a b, c (ep a) (ep b) + c (ep a) (em b) + c (em a) (ep b) + c (em a) (em b) = M a b) →
        ∑ i, ∑ j, (c i j : ℝ) * (r i * r j) = ∑ a, ∑ b, (M a b : ℝ) * (ρ a * ρ b) := by
      intro c M h
      rw [sum_pm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_pm, sum_pm, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [← h]; simp only [hr, ix_ep, ix_em]; push_cast; ring
    have fu : ∀ (c : Fin 24 → Fin 24 → ℤ) (M : Fin 12 → Fin 12 → ℤ), (∀ a b, c (ep a) (ep b) - c (ep a) (em b) - c (em a) (ep b) + c (em a) (em b) = M a b) →
        ∑ i, ∑ j, (c i j : ℝ) * (u i * u j) = ∑ a, ∑ b, (M a b : ℝ) * (θ a * θ b) := by
      intro c M h
      rw [sum_pm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_pm, sum_pm, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [← h]; simp only [hu, ix_ep, ix_em, sg_ep, sg_em]; push_cast; ring
    rw [fr _ _ fC3, fr _ _ fC4, fu _ _ fD3, fu _ _ fD4, u2, ← mul_sum, r2, HA, HP, quad_form, quad_form]
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, d, mul_assoc, ← mul_sum]
    ring

/-! ### The spectrum -/
/-- the eigenvalues of the amplitude block -/
noncomputable def lA (t : ℝ) (i : Fin 12) : ℝ := if i.1 < 9 then 48 * (1 - 17 * t) else if i.1 < 11 then 48 * (2 - 13 * t) else 48 * (47 * t - 1)
/-- the eigenvalues of the phase block -/
noncomputable def lP (t : ℝ) (i : Fin 12) : ℝ := if i.1 < 8 then 72 * (1 - 12 * t) else 0

def x3A (i : Fin 12) : ℤ := if i.1 < 9 then 0 else if i.1 < 11 then -8 else 16
def x4A (i : Fin 12) : ℤ := if i.1 < 9 then 26 else if i.1 < 11 then 42 else 282
def x3P (i : Fin 12) : ℤ := if i.1 < 8 then 4 else -8
def x4P (i : Fin 12) : ℤ := if i.1 < 8 then -22 else -94

lemma vA3 : ∀ a c : Fin 12, ∑ b, tC3 a b * VA b c = VA a c * x3A c := by decide +kernel
lemma vA4 : ∀ a c : Fin 12, ∑ b, tC4 a b * VA b c = VA a c * x4A c := by decide +kernel
lemma vP3 : ∀ a c : Fin 12, ∑ b, tD3 a b * VP b c = VP a c * x3P c := by decide +kernel
lemma vP4 : ∀ a c : Fin 12, ∑ b, tD4 a b * VP b c = VP a c * x4P c := by decide +kernel
lemma vAW : ∀ a c : Fin 12, ∑ b, VA a b * WA b c = if a = c then 12 else 0 := by decide +kernel
lemma vPW : ∀ a c : Fin 12, ∑ b, VP a b * WP b c = if a = c then 6 else 0 := by decide +kernel

/-- the matrix of eigenvectors -/
noncomputable def mt (V : Fin 12 → Fin 12 → ℤ) : Matrix (Fin 12) (Fin 12) ℝ := Matrix.of fun a b => (V a b : ℝ)

lemma mt_unit {V W : Fin 12 → Fin 12 → ℤ} {n : ℤ} (hn : n ≠ 0) (h : ∀ a c : Fin 12, ∑ b, V a b * W b c = if a = c then n else 0) : IsUnit (mt V) := by
  refine IsUnit.of_mul_eq_one ((n : ℝ)⁻¹ • mt W) ?_
  ext a c
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply]
  have h1 : ∑ b, mt V a b * mt W b c = ((if a = c then n else 0 : ℤ) : ℝ) := by rw [← h]; push_cast; rfl
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [h1, Matrix.one_apply]
  split_ifs <;> simp [hn']

lemma eig_mat {V : Fin 12 → Fin 12 → ℤ} {A B : Fin 12 → Fin 12 → ℤ} {x y : Fin 12 → ℤ} (h1 : ∀ a c : Fin 12, ∑ b, A a b * V b c = V a c * x c) (h2 : ∀ a c : Fin 12, ∑ b, B a b * V b c = V a c * y c)
    (c d e : ℝ) : (Matrix.of fun a b => (if a = b then c else 0) + d * (A a b : ℝ) + e * (B a b : ℝ)) * mt V = mt V * Matrix.diagonal fun i => c + d * x i + e * y i := by
  ext a j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  have h1' : ∑ b, (A a b : ℝ) * (V b j : ℝ) = V a j * x j := by exact_mod_cast h1 a j
  have h2' : ∑ b, (B a b : ℝ) * (V b j : ℝ) = V a j * y j := by exact_mod_cast h2 a j
  simp only [Matrix.of_apply, mt, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, h1', h2', ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  ring

theorem HA_eig (t : ℝ) : HA t * mt VA = mt VA * Matrix.diagonal (lA t) := by
  have h := eig_mat vA3 vA4 (48 - 1128 * t) (-6) (12 * t)
  have e1 : (Matrix.of fun a b => (if a = b then 48 - 1128 * t else 0) + (-6) * (tC3 a b : ℝ) + 12 * t * (tC4 a b : ℝ)) = HA t := by ext a b; simp only [HA, Matrix.of_apply]; ring
  have e2 : (fun i => 48 - 1128 * t + (-6) * (x3A i : ℝ) + 12 * t * (x4A i : ℝ)) = lA t := by
    funext i; rw [x3A, x4A, lA]; split_ifs <;> push_cast <;> ring
  rwa [e1, e2] at h
theorem HP_eig (t : ℝ) : HP t * mt VP = mt VP * Matrix.diagonal (lP t) := by
  have h := eig_mat vP3 vP4 (48 - 1128 * t) 6 (-12 * t)
  have e1 : (Matrix.of fun a b => (if a = b then 48 - 1128 * t else 0) + 6 * (tD3 a b : ℝ) + -12 * t * (tD4 a b : ℝ)) = HP t := by ext a b; simp only [HP, Matrix.of_apply]; ring
  have e2 : (fun i => 48 - 1128 * t + 6 * (x3P i : ℝ) + -12 * t * (x4P i : ℝ)) = lP t := by
    funext i; rw [x3P, x4P, lP]; split_ifs <;> push_cast <;> ring
  rwa [e1, e2] at h

lemma charpoly_of_eig {H V : Matrix (Fin 12) (Fin 12) ℝ} {l : Fin 12 → ℝ} (hV : IsUnit V) (h : H * V = V * Matrix.diagonal l) : H.charpoly = ∏ i, (Polynomial.X - Polynomial.C (l i)) := by
  obtain ⟨U, rfl⟩ := hV
  have e : H = U.val * Matrix.diagonal l * U.val⁻¹ := by
    rw [← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 U.isUnit), Matrix.mul_one]
  rw [e, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]

/-- **Remark 5.3.** In the variables `a_d = (1 + ρ_d) e^{iθ_d}` the function `P_t` is critical at `a ≡ 1`, and its Hessian there is the direct
sum of the amplitude block `HA t` and the phase block `HP t`. The amplitude eigenvalues are `48(1-17t)`, `48(2-13t)`, `48(47t-1)` with
multiplicities `9, 2, 1`, and the phase eigenvalues are `72(1-12t)` and `0` with multiplicities `8, 4`. -/
theorem remark_5_3 (t : ℝ) :
    (∀ ρ θ : Fin 12 → ℝ, deriv (fun s : ℝ => Pt t (amp (s • ρ) (s • θ))) 0 = 0 ∧
      deriv (deriv fun s : ℝ => Pt t (amp (s • ρ) (s • θ))) 0 = ρ ⬝ᵥ (HA t *ᵥ ρ) + θ ⬝ᵥ (HP t *ᵥ θ)) ∧
    (HA t).charpoly = (Polynomial.X - Polynomial.C (48 * (1 - 17 * t))) ^ 9 * (Polynomial.X - Polynomial.C (48 * (2 - 13 * t))) ^ 2 * (Polynomial.X - Polynomial.C (48 * (47 * t - 1))) ∧
    (HP t).charpoly = (Polynomial.X - Polynomial.C (72 * (1 - 12 * t))) ^ 8 * Polynomial.X ^ 4 := by
  refine ⟨hess_jet t, ?_, ?_⟩
  · rw [charpoly_of_eig (mt_unit (by norm_num) vAW) (HA_eig t)]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, lA, Fin.val_zero, Fin.val_succ]
    norm_num
    ring
  · rw [charpoly_of_eig (mt_unit (by norm_num) vPW) (HP_eig t)]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, lP, Fin.val_zero, Fin.val_succ]
    norm_num
    ring

lemma sym_tab : (∀ a b : Fin 12, tC3 a b = tC3 b a) ∧ (∀ a b : Fin 12, tC4 a b = tC4 b a) ∧ (∀ a b : Fin 12, tD3 a b = tD3 b a) ∧ ∀ a b : Fin 12, tD4 a b = tD4 b a := by decide +kernel
/-- both blocks are symmetric -/
theorem hess_symm (t : ℝ) : (HA t).IsSymm ∧ (HP t).IsSymm := by
  obtain ⟨h1, h2, h3, h4⟩ := sym_tab
  constructor <;> ext a b <;> simp only [Matrix.transpose_apply, HA, HP, Matrix.of_apply]
  · rw [h1 b a, h2 b a]; simp only [eq_comm]
  · rw [h3 b a, h4 b a]; simp only [eq_comm]

lemma ker_tab : ∀ (a : Fin 12) (j : Fin 4), VP a ⟨8 + j.1, by omega⟩ = ![(Dvec (ep a)).1, (Dvec (ep a)).2.1, (Dvec (ep a)).2.2.1, (Dvec (ep a)).2.2.2] j := by decide +kernel

/-- The zero eigenvalues are the phases `θ_d = λ(d)` with `λ` additive on `ℤ[ζ]`: two translations and two phasons. -/
theorem remark_5_3_kernel (t : ℝ) (c : Fin 4 → ℝ) :
    HP t *ᵥ (fun a => c 0 * (Dvec (ep a)).1 + c 1 * (Dvec (ep a)).2.1 + c 2 * (Dvec (ep a)).2.2.1 + c 3 * (Dvec (ep a)).2.2.2) = 0 := by
  have h : ∀ j : Fin 4, HP t *ᵥ (fun a => (VP a ⟨8 + j.1, by omega⟩ : ℝ)) = 0 := by
    intro j
    funext a
    have h1 := congrFun (congrFun (HP_eig t) a) ⟨8 + j.1, by omega⟩
    rw [Matrix.mul_diagonal, lP, if_neg (by simp), mul_zero] at h1
    exact h1
  have e : (fun a => c 0 * ((Dvec (ep a)).1 : ℝ) + c 1 * (Dvec (ep a)).2.1 + c 2 * (Dvec (ep a)).2.2.1 + c 3 * (Dvec (ep a)).2.2.2)
      = ∑ j : Fin 4, c j • fun a => (VP a ⟨8 + j.1, by omega⟩ : ℝ) := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ker_tab, Fin.sum_univ_four]
    simp
  rw [e, Matrix.mulVec_sum]
  exact sum_eq_zero fun j _ => by rw [Matrix.mulVec_smul, h, smul_zero]
end Dodecagonal.OneStar
