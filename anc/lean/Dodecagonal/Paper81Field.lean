import Dodecagonal.Paper81Est
import Dodecagonal.OpSmooth

/-! # The objects of Section 8 for `L⁴` fields

`B`, `J`, `Z_n` and `Σ_t` are defined with the derivatives of the `L⁴` fields `ψ₁, ψ_q`. For smooth bounded fields they agree with the algebraic
expressions of the previous files. -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap ENNReal InnerProductSpace
open Rep

namespace P81
section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]

/-- `-i(∂₁ + i∂₂)`; the symbol is `(k)_ℂ = k₁ + i k₂` -/
noncomputable def dC (a : Lp ℂ 4 P) : Lp ℂ 4 P := (-I) • (R4 P).D 1 a + (1 : ℂ) • (R4 P).D I a
/-- `(-Δ - ρ²) a` -/
noncomputable def Shl (ρ : ℝ) (a : Lp ℂ 4 P) : Lp ℂ 4 P := -((R4 P).D 1 ((R4 P).D 1 a) + (R4 P).D I ((R4 P).D I a)) - ((ρ ^ 2 : ℝ) : ℂ) • a
/-- `∑_{k,l} ((k-l)_ℂ/2ρ)ⁿ â(k) â(l) e^{i(k+l)x}`: the bilinear Fourier multiplier, written with derivatives -/
noncomputable def Zu (ρ : ℝ) (n : ℕ) (a : Lp ℂ 4 P) : Lp ℂ 2 P :=
  (((1 / (2 * ρ)) ^ n : ℝ) : ℂ) • ∑ j ∈ Finset.range (n + 1), ((-1) ^ j * (n.choose j : ℂ)) • mul4 P ((dC P)^[n - j] a) ((dC P)^[j] a)
/-- `B = (ψ₁², ψ_q², 2ψ₁ψ_q)` -/
noncomputable def BB (a b : Lp ℂ 4 P) : Fin 3 → Lp ℂ 2 P := ![mul4 P a a, mul4 P b b, ((2 : ℝ) : ℂ) • mul4 P a b]
/-- `J = ∂₁ψ₁ ∂₂ψ_q - ∂₂ψ₁ ∂₁ψ_q` -/
noncomputable def JJ (a b : Lp ℂ 4 P) : Lp ℂ 2 P := mul4 P ((R4 P).D 1 a) ((R4 P).D I b) - mul4 P ((R4 P).D I a) ((R4 P).D 1 b)
/-- `Z_n = χ₀(-Δ) (...)` -/
noncomputable def ZZ (χ₀ : ℝ → ℝ) (a b : Lp ℂ 4 P) (n : ℕ) : Fin 2 → Lp ℂ 2 P := ![mult (R2 P) χ₀ (Zu P 1 n a), mult (R2 P) χ₀ (Zu P q n b)]
/-- **`Σ_t[ψ]` of (8.1)**, `ψ = a + b` -/
noncomputable def Sigma (D : Data) (t : ℝ) (χ₀ : ℝ → ℝ) (X1 Xq : ℝ → Fin 3 → ℝ) (a b : Lp ℂ 4 P) : ℝ :=
  SigV (R2 P) D t χ₀ X1 Xq (incl P a) (incl P b) (BB P a b) (JJ P a b) (ZZ P χ₀ a b)
/-- `P_t(ψ) = t 𝔼ψ⁴ - 𝔼ψ³ + (12 - 282 t) 𝔼ψ² + 3384 t - 96` for real `ψ ∈ L⁴` -/
noncomputable def PtF (t : ℝ) (ψ : Lp ℂ 4 P) : ℝ := t * ‖mul4 P ψ ψ‖ ^ 2 - (⟪incl P ψ, mul4 P ψ ψ⟫_ℂ).re + (12 - 282 * t) * ‖incl P ψ‖ ^ 2 + (3384 * t - 96)
variable {P}

/-- a smooth `L⁴` vector with a representative in the algebra of smooth bounded functions -/
structure LS (A : Lp ℂ 4 P) (a : smAlg Ω) : Prop where
  sm : (R4 P).Smooth A
  ae : A =ᵐ[P] a.1
variable {A B : Lp ℂ 4 P} {a b : smAlg Ω}
lemma LS.incl (h : LS A a) : incl P A = cl P a := Lp.ext (((incl_coe A).trans h.ae).trans (cl_coe a).symm)
lemma LS.of_incl (hA : (R4 P).Smooth A) (h : Dodecagonal.incl P A = cl P a) : LS A a := ⟨hA, (incl_coe A).symm.trans (by rw [h]; exact cl_coe a)⟩
lemma LS.mul (h : LS A a) (h' : LS B b) : mul4 P A B = cl P (a * b) := by
  refine Lp.ext ?_
  filter_upwards [mul4_coe A B, h.ae, h'.ae, cl_coe (P := P) (a * b)] with ω e1 e2 e3 e4
  rw [e1, e2, e3, e4]; rfl
lemma LS.D (h : LS A a) (v : ℂ) : LS ((R4 P).D v A) (dvs v a) := by
  refine LS.of_incl (h.sm.D v) ?_
  rw [← D_incl h.sm, h.incl]
  have h1 : (R2 P).HasD v (cl P a) (cl P (dvs v a)) := hasD_cl a v
  have h2 := (smooth_incl h.sm).hasDerivAt v 0
  rw [h.incl] at h2
  simp only [zero_smul, (R2 P).zero'] at h2
  exact h2.unique h1
lemma LS.comb (h : LS A a) (h' : LS B b) (c d : ℂ) : LS (c • A + d • B) (c • a + d • b) := by
  refine LS.of_incl ((h.sm.smul c).add (h'.sm.smul d)) ?_
  rw [map_add, map_smul, map_smul, h.incl, h'.incl, map_add, map_smul, map_smul]
lemma LS.dC (h : LS A a) : LS (dC P A) ((fieldTr P).Z a) := by
  have := (h.D 1).comb (h.D I) (-I) 1
  rw [← derL_dvs] at this; exact this
lemma LS.dC_iter (h : LS A a) (n : ℕ) : LS ((P81.dC P)^[n] A) ((fieldTr P).Z^[n] a) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.dC

lemma LS.shl (h : LS A a) (ρ : ℝ) : LS (Shl P ρ A) (shellOp P (ρ ^ 2) a) := by
  have h1 := (((h.D 1).D 1).comb ((h.D I).D I) (-1) (-1)).comb h 1 (-((ρ ^ 2 : ℝ) : ℂ))
  have e1 : Shl P ρ A = (1 : ℂ) • ((-1 : ℂ) • (R4 P).D 1 ((R4 P).D 1 A) + (-1 : ℂ) • (R4 P).D I ((R4 P).D I A)) + (-((ρ ^ 2 : ℝ) : ℂ)) • A := by rw [Shl]; module
  have e2 : shellOp P (ρ ^ 2) a = (1 : ℂ) • ((-1 : ℂ) • dvs 1 (dvs 1 a) + (-1 : ℂ) • dvs I (dvs I a)) + (-((ρ ^ 2 : ℝ) : ℂ)) • a := by
    have hc : dvs 1 (dvs I a) = dvs I (dvs 1 a) := Subtype.ext (IsSm.dv_comm (f := a.1) a.2 1 I)
    have hd : ∀ (v : ℂ) (c d : ℂ) (x y : smAlg Ω), dvs v (c • x + d • y) = c • dvs v x + d • dvs v y := fun v c d x y => by
      refine Subtype.ext ?_
      change dv v (c • x.1 + d • y.1) = c • dv v x.1 + d • dv v y.1
      rw [IsSm.dv_add (f := c • x.1) (g := d • y.1) (c • x).2 (d • y).2, IsSm.dv_smul (f := x.1) x.2, IsSm.dv_smul (f := y.1) y.2]
    rw [shellOp]
    change derL (-I) 1 (derL (-I) (-1) a) - _ = _
    rw [derL_dvs, derL_dvs, hd, hd, hc]
    have hI : I * I = -1 := I_mul_I
    simp only [smul_add, smul_smul]
    rw [show -I * -I = (-1 : ℂ) by linear_combination hI]
    module
  rw [e1, e2]; exact h1

lemma act_X2 (f : Fin 2 → smAlg Ω) (i j : ℕ) (e : Bool) : (fieldTr P).act f (MvPolynomial.X (0, e) ^ i * MvPolynomial.X (1, e) ^ j)
    = (cond e (fieldTr P).W (fieldTr P).Z)^[i] (f 0) * (cond e (fieldTr P).W (fieldTr P).Z)^[j] (f 1) := by
  have h : (MvPolynomial.X (0, e) ^ i * MvPolynomial.X (1, e) ^ j : MvPolynomial (Fin 2 × Bool) ℂ) = MvPolynomial.monomial (Finsupp.single (0, e) i + Finsupp.single (1, e) j) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
  rw [h, DiffTr.act_monomial, one_smul, DiffTr.mon, Fin.prod_univ_two]
  cases e <;> simp [DiffTr.jet, Finsupp.single_apply]

lemma LS.zu (h : LS A a) {ρ s : ℝ} (hs : s = 1 / ρ ^ 2) {n : ℕ} (hn : Even n) : Zu P ρ n A = cl P ((fieldTr P).zm s false (n / 2) a a) := by
  obtain ⟨m, rfl⟩ := hn
  have e0 : (m + m) / 2 = m := by omega
  rw [e0, DiffTr.zm, DiffTr.zp]
  have e1 : (algebraMap ℝ (MvPolynomial (Fin 2 × Bool) ℂ) (s ^ m) * (algebraMap ℝ _ (1 / 2) * (MvPolynomial.X (0, false) - MvPolynomial.X (1, false))) ^ (2 * m))
      = (((1 / (2 * ρ)) ^ (m + m) : ℝ) : ℂ) • ∑ j ∈ Finset.range (m + m + 1), ((-1) ^ j * ((m + m).choose j : ℂ)) • (MvPolynomial.X (0, false) ^ (m + m - j) * MvPolynomial.X (1, false) ^ j) := by
    have h1 : (algebraMap ℝ (MvPolynomial (Fin 2 × Bool) ℂ) (s ^ m)) * (algebraMap ℝ _ (1 / 2)) ^ (2 * m) = algebraMap ℝ _ ((1 / (2 * ρ)) ^ (m + m)) := by
      rw [← map_pow, ← map_mul]; congr 1
      rw [hs, ← two_mul, pow_mul, pow_mul, ← mul_pow]; congr 1; rw [← one_div_pow, ← mul_pow]; congr 1; rw [one_div_mul_one_div, mul_comm]
    have h2 : ∀ (r : ℝ) (p : MvPolynomial (Fin 2 × Bool) ℂ), algebraMap ℝ (MvPolynomial (Fin 2 × Bool) ℂ) r * p = (r : ℂ) • p := fun r p => by
      rw [← Algebra.smul_def]; exact (Complex.coe_smul r p).symm
    rw [mul_pow, ← mul_assoc, h1, h2, sub_eq_neg_add, add_pow, two_mul m]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow]
    simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]; ring
  rw [e1, map_smul, map_sum, map_smul, map_sum, Zu]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, act_X2, (h.dC_iter _).mul (h.dC_iter _)]; rfl

lemma LS.bb (h : LS A a) (h' : LS B b) : BB P A B = VB P a b := by rw [BB, VB, h.mul h, h'.mul h', h.mul h']
lemma LS.jj (h : LS A a) (h' : LS B b) : JJ P A B = VJ P a b := by
  rw [JJ, VJ, (h.D 1).mul (h'.D I), (h.D I).mul (h'.D 1), ← map_sub, ← map_smul]
  congr 1
  have e : (fieldTr P).jj a b = (fieldTr P).W a * (fieldTr P).Z b - (fieldTr P).Z a * (fieldTr P).W b := by
    have h1 := act_X2 (P := P)
    rw [DiffTr.jj, DiffTr.jp, map_sub]
    have k1 : (MvPolynomial.X (0, true) * MvPolynomial.X (1, false) : MvPolynomial (Fin 2 × Bool) ℂ) = MvPolynomial.monomial (Finsupp.single (0, true) 1 + Finsupp.single (1, false) 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have k2 : (MvPolynomial.X (0, false) * MvPolynomial.X (1, true) : MvPolynomial (Fin 2 × Bool) ℂ) = MvPolynomial.monomial (Finsupp.single (0, false) 1 + Finsupp.single (1, true) 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    rw [k1, k2, DiffTr.act_monomial, DiffTr.act_monomial, one_smul, one_smul, DiffTr.mon, DiffTr.mon, Fin.prod_univ_two, Fin.prod_univ_two]
    simp [DiffTr.jet, Finsupp.single_apply]
  rw [e]
  change _ = (I / 2) • (derL (-I) (-1) a * derL (-I) 1 b - derL (-I) 1 a * derL (-I) (-1) b)
  rw [derL_dvs, derL_dvs, derL_dvs, derL_dvs]
  have hI : (algebraMap ℂ (smAlg Ω) I) * algebraMap ℂ (smAlg Ω) I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  have h2 : (algebraMap ℂ (smAlg Ω) (1 / 2)) * 2 = 1 := by rw [← map_ofNat (algebraMap ℂ (smAlg Ω)) 2, ← map_mul]; norm_num
  simp only [Algebra.smul_def, map_neg, map_one, show I / 2 = I * (1 / 2) by ring, map_mul]
  linear_combination (dvs 1 a * dvs I b - dvs I a * dvs 1 b) * (algebraMap ℂ (smAlg Ω) (1 / 2) * 2 * hI - h2)

lemma LS.zz (h : LS A a) (h' : LS B b) (χ₀ : ℝ → ℝ) {n : ℕ} (hn : Even n) : ZZ P χ₀ A B n = VZ P χ₀ a b n := by
  rw [ZZ, VZ, h.zu (s := 1) (by norm_num) hn, h'.zu (s := 1 / rr) (by rw [q2r]) hn]

lemma SigV_congr {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (R : Rep X) (D : Data) (t : ℝ) (χ₀ : ℝ → ℝ) (X1 Xq : ℝ → Fin 3 → ℝ) {u u' v v' : X} {B B' : Fin 3 → X} {J J' : X} {Z Z' : ℕ → Fin 2 → X}
    (hu : u = u') (hv : v = v') (hB : B = B') (hJ : J = J') (hZ : ∀ n ∈ D.evn, Z n = Z' n) : SigV R D t χ₀ X1 Xq u v B J Z = SigV R D t χ₀ X1 Xq u' v' B' J' Z' := by
  subst hu hv hB hJ
  rw [SigV, SigV]; congr 1
  exact Finset.sum_congr rfl fun n hn => by rw [hZ n hn]
/-- **the two definitions of `Σ_t` agree** -/
theorem LS.sigma (h : LS A a) (h' : LS B b) (D : Data) (t : ℝ) (χ₀ : ℝ → ℝ) (X1 Xq : Fin 3 → Polynomial ℝ) :
    Sigma P D t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) A B = SigS P D t χ₀ X1 Xq a b :=
  SigV_congr _ _ _ _ _ _ h.incl h'.incl (h.bb h') (h.jj h') fun n hn => h.zz h' χ₀ (Finset.mem_filter.1 hn).2.2
end
end P81
end Dodecagonal
