import Dodecagonal.Hadamard
import Dodecagonal.Basic

/-! # Lemma 8.2: smooth division on the variety of closed polygons with sides on the two circles

The lemma is proved without the assumption of rotation invariance, and Morse's lemma is replaced by an explicit factorization near the collinear quadruples. -/

namespace Dodecagonal
open Filter Topology MeasureTheory Set
open scoped ContDiff InnerProductSpace

/-- the space `∑ kᵢ = 0` -/
noncomputable def Zs (n : ℕ) : Submodule ℝ (Fin n → ℂ) := LinearMap.ker (∑ i, LinearMap.proj i : (Fin n → ℂ) →ₗ[ℝ] ℂ)
lemma mem_Zs {n : ℕ} {k : Fin n → ℂ} : k ∈ Zs n ↔ ∑ i, k i = 0 := by simp [Zs, LinearMap.sum_apply]

/-- `|kᵢ|² - ρᵢ²` -/
noncomputable def uu {n : ℕ} (ρ : Fin n → ℝ) (i : Fin n) (k : Zs n) : ℝ := ‖k.1 i‖ ^ 2 - ρ i ^ 2

/-- the variety `V` -/
def Vr {n : ℕ} (ρ : Fin n → ℝ) : Set (Zs n) := {k | ∀ i, ‖k.1 i‖ = ρ i}

/-- a quadratic polynomial along a line -/
lemma quad_deriv {f : ℝ → ℝ} {c0 c1 c2 : ℝ} (h : ∀ t, f t = c0 + t * c1 + t ^ 2 * c2) : HasDerivAt f c1 0 := by
  have e : f = fun t => c0 + t * c1 + t ^ 2 * c2 := funext h
  rw [e]
  have := (((hasDerivAt_id (0 : ℝ)).mul_const c1).const_add c0).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c2)
  convert! this using 1
  simp

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- the derivative from its values along lines -/
lemma fderiv_line {v : E → F} {p e : E} {h : F} (hv : ContDiffAt ℝ ∞ v p) (hd : HasDerivAt (fun t : ℝ => v (p + t • e)) h 0) : fderiv ℝ v p e = h :=
  ((hv.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt e).unique hd
end

lemma cd_nsq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℝ) : ContDiff ℝ ∞ fun x => ‖f x‖ ^ 2 - c := (hf.norm_sq ℝ).sub contDiff_const
lemma cd_uu {n : ℕ} (ρ : Fin n → ℝ) (i : Fin n) : ContDiff ℝ ∞ (uu ρ i) := by
  refine cd_nsq (f := fun k : Zs n => k.1 i) ?_ _
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).comp (Zs n).subtypeL).contDiff

/-- the derivatives of the `|kᵢ|²` are independent unless all `kᵢ` are collinear -/
lemma collinear_of {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) {k : Zs n} (hk : k ∈ Vr ρ) (hs : ¬ Function.Surjective (fderiv ℝ (fun x i => uu ρ i x) k)) :
    ∃ (e : ℂ) (c : Fin n → ℝ), ‖e‖ = 1 ∧ (∀ i, k.1 i = c i • e) ∧ (∀ i, c i = ρ i ∨ c i = -ρ i) := by
  have hv : ContDiff ℝ ∞ (fun x i => uu ρ i x) := contDiff_pi.2 fun i => cd_uu ρ i
  set L := fderiv ℝ (fun x i => uu ρ i x) k with hL
  have hLd : ∀ d : Zs n, L d = fun i => 2 * ⟪k.1 i, d.1 i⟫_ℝ := fun d => by
    refine fderiv_line hv.contDiffAt (hasDerivAt_pi.2 fun i => ?_)
    refine quad_deriv (c0 := ‖k.1 i‖ ^ 2 - ρ i ^ 2) (c2 := ‖d.1 i‖ ^ 2) fun t => ?_
    change ‖k.1 i + t • d.1 i‖ ^ 2 - ρ i ^ 2 = _
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hr : LinearMap.range (L : Zs n →ₗ[ℝ] (Fin n → ℝ)) < ⊤ := lt_top_iff_ne_top.2 fun h => hs (LinearMap.range_eq_top.1 h)
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hr
  set l : Fin n → ℝ := fun i => f (Pi.single i 1) with hl
  have hfl : ∀ y : Fin n → ℝ, f y = ∑ i, y i * l i := fun y => by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (y i) : Fin n → ℝ) = y i • Pi.single i 1 := by rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul]
  have heq : ∀ i j, l i • k.1 i = l j • k.1 j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    refine ext_inner_right ℝ fun z => ?_
    set d : Zs n := ⟨Pi.single i z - Pi.single j z, by rw [mem_Zs]; simp [Finset.sum_sub_distrib]⟩ with hd
    have h1 : f (L d) = 0 := hf ⟨d, rfl⟩
    rw [hfl, hLd] at h1
    have h2 : ∀ m, 2 * ⟪k.1 m, d.1 m⟫_ℝ * l m = (if m = i then 2 * ⟪k.1 i, z⟫_ℝ * l i else 0) - (if m = j then 2 * ⟪k.1 j, z⟫_ℝ * l j else 0) := fun m => by
      by_cases h3 : m = i
      · subst h3; simp [hd, hij]
      · by_cases h4 : m = j
        · subst h4; simp [hd, h3, inner_neg_right]; ring
        · simp [hd, h3, h4]
    rw [Finset.sum_congr rfl fun m _ => h2 m, Finset.sum_sub_distrib] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    rw [real_inner_smul_left, real_inner_smul_left]; linarith
  obtain ⟨i0, hi0⟩ : ∃ i, l i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (LinearMap.ext fun y => by rw [hfl]; simp [h])
  have hk0 : ∀ i, k.1 i ≠ 0 := fun i h => by have := hk i; rw [h, norm_zero] at this; exact (hρ i).ne this
  set w := l i0 • k.1 i0 with hw
  have hw0 : w ≠ 0 := smul_ne_zero hi0 (hk0 i0)
  have hli : ∀ i, l i ≠ 0 := fun i h => hw0 (by rw [hw, heq i0 i, h, zero_smul])
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hki : ∀ i, k.1 i = ((l i)⁻¹ * ‖w‖) • (‖w‖⁻¹ • w) := fun i => by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hwn.ne', mul_one, hw, heq i0 i, smul_smul, inv_mul_cancel₀ (hli i), one_smul]
  have he : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  refine ⟨‖w‖⁻¹ • w, fun i => (l i)⁻¹ * ‖w‖, he, hki, fun i => ?_⟩
  have h1 := hk i
  rw [hki i, norm_smul, he, mul_one, Real.norm_eq_abs] at h1
  rcases abs_choice ((l i)⁻¹ * ‖w‖) with h2 | h2
  · left; rw [← h1, h2]
  · right; rw [← h1, h2, neg_neg]

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- division near a collinear quadruple `(a e, -a e, c e, -c e)`: there `|k₄|² - |k₃|²` factorizes, modulo `|k₁|² - |k₂|²`, into two functions with independent differentials -/
lemma saddle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c = b ∨ c = -b) (κ : Fin 4 → E →L[ℝ] ℂ) (h0 : ∀ x, κ 0 x + κ 1 x + κ 2 x + κ 3 x = 0)
    (hs : ∀ x y z, ∃ e, κ 0 e = x ∧ κ 1 e = y ∧ κ 2 e = z) {p : E} {e : ℂ} (he : ‖e‖ = 1) (p0 : κ 0 p = a • e) (p1 : κ 1 p = -a • e) (p2 : κ 2 p = c • e)
    {f : E → F} (hf : Sm f p) (hz : ∀ᶠ x in 𝓝 p, ‖κ 0 x‖ ^ 2 - a ^ 2 = 0 → ‖κ 1 x‖ ^ 2 - a ^ 2 = 0 → ‖κ 2 x‖ ^ 2 - b ^ 2 = 0 → ‖κ 3 x‖ ^ 2 - b ^ 2 = 0 → f x = 0) :
    ∃ g : Fin 4 → E → F, (∀ i, Sm (g i) p) ∧ ∀ᶠ x in 𝓝 p, f x = (‖κ 0 x‖ ^ 2 - a ^ 2) • g 0 x + (‖κ 1 x‖ ^ 2 - a ^ 2) • g 1 x + (‖κ 2 x‖ ^ 2 - b ^ 2) • g 2 x + (‖κ 3 x‖ ^ 2 - b ^ 2) • g 3 x := by
  have hc0 : c ≠ 0 := by rcases hc with h | h <;> rw [h] <;> [exact hb.ne'; exact neg_ne_zero.2 hb.ne']
  have hc2 : c ^ 2 = b ^ 2 := by rcases hc with h | h <;> rw [h]; ring
  have cre : ∀ i, ContDiff ℝ ∞ fun x => (κ i x).re := fun i => (Complex.reCLM.comp (κ i)).contDiff
  have cim : ∀ i, ContDiff ℝ ∞ fun x => (κ i x).im := fun i => (Complex.imCLM.comp (κ i)).contDiff
  have r0 := cre 0; have r1 := cre 1; have r2 := cre 2; have i0 := cim 0; have i1 := cim 1; have i2 := cim 2
  set U : E → ℝ := fun x => ((κ 0 x).im + (κ 1 x).im) * ((κ 0 x).re - (κ 1 x).re) - ((κ 0 x).re + (κ 1 x).re) * ((κ 0 x).im - (κ 1 x).im) with hU
  set N : E → ℝ := fun x => ((κ 0 x).re - (κ 1 x).re) * (κ 2 x).im - ((κ 0 x).im - (κ 1 x).im) * (κ 2 x).re with hN
  set D : E → ℝ := fun x => ((κ 0 x).re - (κ 1 x).re) ^ 2 + ((κ 0 x).im - (κ 1 x).im) ^ 2 with hD
  set R : E → ℝ := fun x => ((κ 0 x).re + (κ 1 x).re) * ((κ 0 x).re - (κ 1 x).re) + ((κ 0 x).im + (κ 1 x).im) * ((κ 0 x).im - (κ 1 x).im)
    + 2 * (((κ 0 x).re - (κ 1 x).re) * (κ 2 x).re + ((κ 0 x).im - (κ 1 x).im) * (κ 2 x).im) with hR
  have cU : ContDiff ℝ ∞ U := by rw [hU]; fun_prop
  have cN : ContDiff ℝ ∞ N := by rw [hN]; fun_prop
  have cD : ContDiff ℝ ∞ D := by rw [hD]; fun_prop
  have cR : ContDiff ℝ ∞ R := by rw [hR]; fun_prop
  have cW : ContDiff ℝ ∞ fun x => U x + 2 * N x := by fun_prop
  have nsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have key : ∀ x, U x * (U x + 2 * N x) = D x * ((‖κ 3 x‖ ^ 2 - b ^ 2) - (‖κ 2 x‖ ^ 2 - b ^ 2)) - ((‖κ 0 x‖ ^ 2 - a ^ 2) - (‖κ 1 x‖ ^ 2 - a ^ 2)) * R x := fun x => by
    have e3 : κ 3 x = -(κ 0 x + κ 1 x + κ 2 x) := by linear_combination h0 x
    rw [e3, norm_neg]
    simp only [nsq, hU, hN, hD, hR, Complex.add_re, Complex.add_im]
    ring
  have cv : ContDiff ℝ ∞ fun x => ((‖κ 0 x‖ ^ 2 - a ^ 2, ‖κ 1 x‖ ^ 2 - a ^ 2, ‖κ 2 x‖ ^ 2 - b ^ 2) : ℝ × ℝ × ℝ) :=
    (cd_nsq (κ 0).contDiff _).prodMk ((cd_nsq (κ 1).contDiff _).prodMk (cd_nsq (κ 2).contDiff _))
  have hne : e.re ^ 2 + e.im ^ 2 = 1 := by rw [← nsq, he, one_pow]
  obtain ⟨A, B, hA, hB, h⟩ := hadamard2 (v := fun x => ((‖κ 0 x‖ ^ 2 - a ^ 2, ‖κ 1 x‖ ^ 2 - a ^ 2, ‖κ 2 x‖ ^ 2 - b ^ 2) : ℝ × ℝ × ℝ)) (u := U) (w := fun x => U x + 2 * N x)
    (smC cv) (smC cU) (smC cW) (by
      rintro ⟨⟨t1, t2, t3⟩, tU, tW⟩
      set β := tU / (2 * a) with hβ
      set δ := ((tW - tU) / 2 + β * c) / (2 * a) with hδ
      obtain ⟨d, d0, d1, d2⟩ := hs ((t1 / (2 * a)) • e + β • (Complex.I * e)) ((-t2 / (2 * a)) • e) ((t3 / (2 * c)) • e + δ • (Complex.I * e))
      refine ⟨d, fderiv_line (cv.prodMk (cU.prodMk cW)).contDiffAt ?_⟩
      have eN : HasDerivAt (fun t : ℝ => N (p + t • d)) ((tW - tU) / 2) 0 := by
        have h1 := quad_deriv (f := fun t : ℝ => N (p + t • d)) (c0 := N p) (c2 := N d) (c1 := ((κ 0 p).re - (κ 1 p).re) * (κ 2 d).im - ((κ 0 p).im - (κ 1 p).im) * (κ 2 d).re
          + (((κ 0 d).re - (κ 1 d).re) * (κ 2 p).im - ((κ 0 d).im - (κ 1 d).im) * (κ 2 p).re)) (fun t => by
            simp only [hN, map_add, map_smul, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring)
        convert! h1 using 1
        rw [p0, p1, p2, d0, d1, d2]
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        have h2 : (tW - tU) / 2 = (2 * a * δ - β * c) * (e.re ^ 2 + e.im ^ 2) := by rw [hne, hδ]; field_simp; ring
        rw [h2]; ring
      have eU : HasDerivAt (fun t : ℝ => U (p + t • d)) tU 0 := by
        have h1 := quad_deriv (f := fun t : ℝ => U (p + t • d)) (c0 := U p) (c2 := U d) (c1 := ((κ 0 p).im + (κ 1 p).im) * ((κ 0 d).re - (κ 1 d).re) - ((κ 0 p).re + (κ 1 p).re) * ((κ 0 d).im - (κ 1 d).im)
          + (((κ 0 d).im + (κ 1 d).im) * ((κ 0 p).re - (κ 1 p).re) - ((κ 0 d).re + (κ 1 d).re) * ((κ 0 p).im - (κ 1 p).im))) (fun t => by
            simp only [hU, map_add, map_smul, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring)
        convert! h1 using 1
        rw [p0, p1, d0, d1]
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        have h2 : tU = 2 * a * β * (e.re ^ 2 + e.im ^ 2) := by rw [hne, hβ]; field_simp
        rw [h2]; ring
      have eS : ∀ (i : Fin 4) (r s : ℝ) (z : ℂ), κ i p = r • e → κ i d = s • e + z → e.re * z.re + e.im * z.im = 0 → ∀ m : ℝ, HasDerivAt (fun t : ℝ => ‖κ i (p + t • d)‖ ^ 2 - m) (2 * r * s) 0 := by
        intro i r s z h1 h2 h3 m
        have h4 := quad_deriv (f := fun t : ℝ => ‖κ i (p + t • d)‖ ^ 2 - m) (c0 := ‖κ i p‖ ^ 2 - m) (c2 := ‖κ i d‖ ^ 2) (c1 := 2 * ((κ i p).re * (κ i d).re + (κ i p).im * (κ i d).im)) (fun t => by
          simp only [nsq, map_add, map_smul, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring)
        convert! h4 using 1
        rw [h1, h2]
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
        linear_combination (-2 * r * s) * hne - 2 * r * h3
      have eW : HasDerivAt (fun t : ℝ => U (p + t • d) + 2 * N (p + t • d)) tW 0 := by
        have := eU.add (eN.const_mul 2)
        convert! this using 1; ring
      have hI : ∀ m : ℝ, e.re * (m • (Complex.I * e)).re + e.im * (m • (Complex.I * e)).im = 0 := fun m => by
        simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      have s0 := eS 0 _ _ _ p0 d0 (hI _) (a ^ 2)
      have s1 := eS 1 _ _ 0 p1 (by rw [d1, add_zero]) (by simp) (a ^ 2)
      have s2 := eS 2 _ _ _ p2 d2 (hI _) (b ^ 2)
      have q0 : 2 * a * (t1 / (2 * a)) = t1 := by field_simp
      have q1 : 2 * (-a) * (-t2 / (2 * a)) = t2 := by field_simp
      have q2 : 2 * c * (t3 / (2 * c)) = t3 := by field_simp
      rw [q0] at s0; rw [q1] at s1; rw [q2] at s2
      exact (s0.prodMk (s1.prodMk s2)).prodMk (eU.prodMk eW)) hf (by
      have hD0 : ∀ᶠ x in 𝓝 p, D x ≠ 0 := by
        refine cD.continuous.continuousAt.eventually_ne ?_
        have : D p = 4 * a ^ 2 * (e.re ^ 2 + e.im ^ 2) := by
          simp only [hD, p0, p1, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring
        rw [this, hne]; positivity
      filter_upwards [hz, hD0] with x hx hx0 h1 h2
      simp only [Prod.mk_eq_zero] at h1
      refine hx h1.1 h1.2.1 h1.2.2 ?_
      have hk := key x
      rw [h2, h1.1, h1.2.1, h1.2.2] at hk
      have h3 : D x * (‖κ 3 x‖ ^ 2 - b ^ 2) = 0 := by linear_combination -hk
      exact (mul_eq_zero.1 h3).resolve_left hx0)
  refine ⟨![fun x => A x (1, 0, 0) - R x • B x, fun x => A x (0, 1, 0) + R x • B x, fun x => A x (0, 0, 1) - D x • B x, fun x => D x • B x], fun i => ?_, ?_⟩
  · have hAc : ∀ y, Sm (fun x => A x y) p := fun y => hA.mono fun x hx => hx.clm_apply contDiffAt_const
    fin_cases i
    · exact (hAc _).sub ((smC cR).smul hB)
    · exact (hAc _).add ((smC cR).smul hB)
    · exact (hAc _).sub ((smC cD).smul hB)
    · exact (smC cD).smul hB
  · filter_upwards [h] with x hx
    rw [hx, key]
    have h1 : ∀ t1 t2 t3 : ℝ, A x (t1, t2, t3) = t1 • A x (1, 0, 0) + t2 • A x (0, 1, 0) + t3 • A x (0, 0, 1) := fun t1 t2 t3 => by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]; simp
    rw [h1]
    change _ = _ • (A x (1, 0, 0) - R x • B x) + _ • (A x (0, 1, 0) + R x • B x) + _ • (A x (0, 0, 1) - D x • B x) + _ • (D x • B x)
    module

/-- local division property -/
def LocDiv {n : ℕ} (ρ : Fin n → ℝ) (m : Zs n → F) (k : Zs n) : Prop := ∃ g : Fin n → Zs n → F, (∀ i, Sm (g i) k) ∧ ∀ᶠ x in 𝓝 k, m x = ∑ i, uu ρ i x • g i x

variable {n : ℕ} {ρ : Fin n → ℝ} {m : Zs n → F} {k : Zs n}
lemma mem_Vr (hρ : ∀ i, 0 < ρ i) {x : Zs n} : x ∈ Vr ρ ↔ ∀ i, uu ρ i x = 0 := by
  refine forall_congr' fun i => ?_
  rw [uu, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (hρ i).le]

/-- away from `V` one can divide by one of the functions -/
lemma locDiv_off (hρ : ∀ i, 0 < ρ i) (hm : Sm m k) (hk : k ∉ Vr ρ) : LocDiv ρ m k := by
  rw [mem_Vr hρ] at hk
  push Not at hk
  obtain ⟨i, hi⟩ := hk
  have h1 : ∀ᶠ x in 𝓝 k, uu ρ i x ≠ 0 := (cd_uu ρ i).continuous.continuousAt.eventually_ne hi
  refine ⟨fun j x => if j = i then (uu ρ i x)⁻¹ • m x else 0, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · simp only [hj, if_true]
      filter_upwards [hm, h1] with x h2 h3 using ((cd_uu ρ i).contDiffAt.inv h3).smul h2
    · simp only [hj, if_false]; exact smC contDiff_const
  · filter_upwards [h1] with x h2
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [smul_smul, mul_inv_cancel₀ h2, one_smul]

/-- at a point of `V` where the differentials are independent -/
lemma locDiv_reg (hρ : ∀ i, 0 < ρ i) (hm : Sm m k) (hk : k ∈ Vr ρ) (hz : ∀ᶠ x in 𝓝 k, x ∈ Vr ρ → m x = 0) (hs : Function.Surjective (fderiv ℝ (fun x i => uu ρ i x) k)) : LocDiv ρ m k := by
  have hv : ContDiff ℝ ∞ (fun x i => uu ρ i x) := contDiff_pi.2 fun i => cd_uu ρ i
  obtain ⟨A, hA, h⟩ := hadamard (smC hv) (funext fun i => (mem_Vr hρ).1 hk i) hs hm (by
    filter_upwards [hz] with x hx h1
    exact hx ((mem_Vr hρ).2 fun i => congrFun h1 i))
  refine ⟨fun i x => A x (Pi.single i 1), fun i => hA.mono fun x hx => hx.clm_apply contDiffAt_const, ?_⟩
  filter_upwards [h] with x hx
  rw [hx]
  conv_lhs => rw [← Finset.univ_sum_single (fun i => uu ρ i x)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (uu ρ i x) : Fin n → ℝ) = uu ρ i x • Pi.single i 1 := by rw [← Pi.single_smul]; simp
  rw [this, map_smul]
end

/-- `q` is irrational: an integer relation `m + n q = 0` is trivial -/
lemma int_q {m n : ℤ} (h : (m : ℝ) + n * q = 0) : m = 0 ∧ n = 0 := by
  have h1 : ((m ^ 2 - 2 * n ^ 2 : ℤ) : ℝ) + (-n ^ 2 : ℤ) * √3 = 0 := by
    have h2 : (m : ℝ) = -(n * q) := by linarith
    have h3 : q ^ 2 = 2 + √3 := q_sq
    push_cast; rw [h2]; linear_combination (n : ℝ) ^ 2 * h3
  have hn : n = 0 := by have := (int_sqrt3 h1).2; simpa using this
  subst hn
  refine ⟨?_, rfl⟩
  have : (m : ℝ) = 0 := by simpa using h
  exact_mod_cast this
def sgT : Fin 4 → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1), (0, -1)]
lemma sgT_of {ρ c : ℝ} (hρ : ρ = 1 ∨ ρ = q) (hc : c = ρ ∨ c = -ρ) : ∃ j, c = (sgT j).1 + (sgT j).2 * q := by
  rcases hρ with rfl | rfl <;> rcases hc with rfl | rfl
  · exact ⟨0, by simp [sgT]⟩
  · exact ⟨1, by simp [sgT]⟩
  · exact ⟨2, by simp [sgT]⟩
  · exact ⟨3, by simp [sgT]⟩
lemma sgT_sum {n : ℕ} {c : Fin n → ℝ} {j : Fin n → Fin 4} (hj : ∀ i, c i = (sgT (j i)).1 + (sgT (j i)).2 * q) (h0 : ∑ i, c i = 0) :
    ∑ i, (sgT (j i)).1 = 0 ∧ ∑ i, (sgT (j i)).2 = 0 := by
  refine int_q ?_
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← h0]
  exact Finset.sum_congr rfl fun i _ => (hj i).symm
/-- the signs of a collinear closed quadruple pair equal lengths -/
lemma pairs {ρ c : Fin 4 → ℝ} (hρ : ∀ i, ρ i = 1 ∨ ρ i = q) (hc : ∀ i, c i = ρ i ∨ c i = -ρ i) (h0 : ∑ i, c i = 0) :
    ∃ σ : Equiv.Perm (Fin 4), c (σ 1) = -c (σ 0) ∧ c (σ 3) = -c (σ 2) := by
  choose j hj using fun i => sgT_of (hρ i) (hc i)
  have hd : ∀ j : Fin 4 → Fin 4, ∑ i, (sgT (j i)).1 = 0 → ∑ i, (sgT (j i)).2 = 0 → ∃ σ : Equiv.Perm (Fin 4), sgT (j (σ 1)) = -sgT (j (σ 0)) ∧ sgT (j (σ 3)) = -sgT (j (σ 2)) := by
    decide +kernel
  obtain ⟨h1, h2⟩ := sgT_sum hj h0
  obtain ⟨σ, h3, h4⟩ := hd j h1 h2
  refine ⟨σ, ?_, ?_⟩
  · rw [hj, hj, h3, Prod.fst_neg, Prod.snd_neg]; push_cast; ring
  · rw [hj, hj, h4, Prod.fst_neg, Prod.snd_neg]; push_cast; ring
lemma no_triple {ρ c : Fin 3 → ℝ} (hρ : ∀ i, ρ i = 1 ∨ ρ i = q) (hc : ∀ i, c i = ρ i ∨ c i = -ρ i) (h0 : ∑ i, c i = 0) : False := by
  choose j hj using fun i => sgT_of (hρ i) (hc i)
  have hd : ∀ j : Fin 3 → Fin 4, ∑ i, (sgT (j i)).1 = 0 → ∑ i, (sgT (j i)).2 = 0 → False := by decide +kernel
  obtain ⟨h1, h2⟩ := sgT_sum hj h0
  exact hd j h1 h2

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
lemma rho_pos {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i = 1 ∨ ρ i = q) (i : Fin n) : 0 < ρ i := by
  rcases hρ i with h | h <;> rw [h]; exacts [one_pos, q_pos]
lemma col_sum {n : ℕ} {k : Zs n} {e : ℂ} {c : Fin n → ℝ} (he : ‖e‖ = 1) (hk : ∀ i, k.1 i = c i • e) : ∑ i, c i = 0 := by
  have h1 := mem_Zs.1 k.2
  rw [Finset.sum_congr rfl fun i _ => hk i, ← Finset.sum_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_right fun h => by rw [h, norm_zero] at he; exact zero_ne_one he

lemma locDiv3 {ρ : Fin 3 → ℝ} (hρ : ∀ i, ρ i = 1 ∨ ρ i = q) {m : Zs 3 → F} {k : Zs 3} (hm : Sm m k) (hz : ∀ᶠ x in 𝓝 k, x ∈ Vr ρ → m x = 0) : LocDiv ρ m k := by
  by_cases hk : k ∈ Vr ρ
  · refine locDiv_reg (rho_pos hρ) hm hk hz ?_
    by_contra h
    obtain ⟨e, c, he, h1, h2⟩ := collinear_of (rho_pos hρ) hk h
    exact no_triple hρ h2 (col_sum he h1)
  · exact locDiv_off (rho_pos hρ) hm hk

lemma locDiv4 {ρ : Fin 4 → ℝ} (hρ : ∀ i, ρ i = 1 ∨ ρ i = q) {m : Zs 4 → F} {k : Zs 4} (hm : Sm m k) (hz : ∀ᶠ x in 𝓝 k, x ∈ Vr ρ → m x = 0) : LocDiv ρ m k := by
  by_cases hk : k ∈ Vr ρ
  swap
  · exact locDiv_off (rho_pos hρ) hm hk
  by_cases hs : Function.Surjective (fderiv ℝ (fun x i => uu ρ i x) k)
  · exact locDiv_reg (rho_pos hρ) hm hk hz hs
  obtain ⟨e, c, he, h1, h2⟩ := collinear_of (rho_pos hρ) hk hs
  obtain ⟨σ, s1, s2⟩ := pairs hρ h2 (col_sum he h1)
  have habs : ∀ i, |c i| = ρ i := fun i => by rw [← hk i, h1 i, norm_smul, he, mul_one, Real.norm_eq_abs]
  have r1 : ρ (σ 1) = ρ (σ 0) := by rw [← habs, ← habs, s1, abs_neg]
  have r3 : ρ (σ 3) = ρ (σ 2) := by rw [← habs, ← habs, s2, abs_neg]
  have ha := rho_pos hρ (σ 0)
  have hb := rho_pos hρ (σ 2)
  set s := c (σ 0) / ρ (σ 0) with hs'
  have hss : s * s = 1 := by
    rw [hs', div_mul_div_comm, div_eq_one_iff_eq (by positivity), ← abs_mul_abs_self (c (σ 0)), habs]
  have hc0 : c (σ 0) = ρ (σ 0) * s := by rw [hs']; field_simp
  set κ : Fin 4 → Zs 4 →L[ℝ] ℂ := fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) (σ i)).comp (Zs 4).subtypeL with hκ
  have hκ' : ∀ i (x : Zs 4), κ i x = x.1 (σ i) := fun i x => rfl
  obtain ⟨g, hg, h⟩ := saddle (a := ρ (σ 0)) (b := ρ (σ 2)) (c := c (σ 2) * s) ha hb (by
      have : |c (σ 2) * s| = ρ (σ 2) := by
        rw [abs_mul, habs]
        have : |s| = 1 := by rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs, sq, hss, one_pow]
        rw [this, mul_one]
      rcases abs_choice (c (σ 2) * s) with h3 | h3
      · left; rw [← h3, this]
      · right; rw [← this, h3, neg_neg]) κ (fun x => by
      have h3 := mem_Zs.1 x.2
      rw [← Equiv.sum_comp σ, Fin.sum_univ_four] at h3
      exact h3) (fun x y z => by
      refine ⟨⟨fun j => ![x, y, z, -(x + y + z)] (σ.symm j), ?_⟩, ?_⟩
      · rw [mem_Zs, Equiv.sum_comp σ.symm (fun j => ![x, y, z, -(x + y + z)] j), Fin.sum_univ_four]
        simp
      · simp [hκ']) (p := k) (e := s • e) (by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, ← abs_one, ← sq_eq_sq_iff_abs_eq_abs, sq, hss, one_pow]) (by
      rw [hκ', h1, hc0, smul_smul]) (by rw [hκ', h1, s1, hc0, smul_smul]; ring_nf) (by rw [hκ', h1, smul_smul, mul_assoc, hss, mul_one]) hm (by
      filter_upwards [hz] with x hx a1 a2 a3 a4
      refine hx ((mem_Vr (rho_pos hρ)).2 fun i => ?_)
      obtain ⟨j, rfl⟩ := σ.surjective i
      fin_cases j
      · exact a1
      · change ‖x.1 (σ 1)‖ ^ 2 - ρ (σ 1) ^ 2 = 0; rw [r1]; exact a2
      · exact a3
      · change ‖x.1 (σ 3)‖ ^ 2 - ρ (σ 3) ^ 2 = 0; rw [r3]; exact a4)
  refine ⟨fun j => g (σ.symm j), fun j => hg _, ?_⟩
  filter_upwards [h] with x hx
  rw [hx, ← Equiv.sum_comp σ, Fin.sum_univ_four]
  simp only [Equiv.symm_apply_apply, uu, r1, r3, hκ']
end

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
open scoped Manifold
/-- from local to global division -/
lemma glob_div [FiniteDimensional ℝ F] {n : ℕ} {ρ : Fin n → ℝ} {m : Zs n → F} (hloc : ∀ k : Zs n, Sm m k → (∀ᶠ x in 𝓝 k, x ∈ Vr ρ → m x = 0) → LocDiv ρ m k)
    {O : Set (Zs n)} (hO : IsOpen O) (hV : Vr ρ ⊆ O) (hm : ContDiffOn ℝ ∞ m O) (h0 : ∀ x ∈ Vr ρ, m x = 0) :
    ∃ g : Fin n → Zs n → F, (∀ i, ContDiff ℝ ∞ (g i)) ∧ ∃ O' : Set (Zs n), IsOpen O' ∧ Vr ρ ⊆ O' ∧ ∀ x ∈ O', m x = ∑ i, (‖x.1 i‖ ^ 2 - ρ i ^ 2) • g i x := by
  have hVc : IsClosed (Vr ρ) := by
    have : Vr ρ = ⋂ i, {k : Zs n | ‖k.1 i‖ = ρ i} := by ext; simp [Vr]
    rw [this]
    exact isClosed_iInter fun i => isClosed_eq (((continuous_apply i).comp continuous_subtype_val).norm) continuous_const
  obtain ⟨O', hO', h1, h2⟩ := normal_exists_closure_subset hVc hO hV
  set t : Zs n → Set (Fin n → F) := fun x => {v | x ∈ closure O' → m x = ∑ i, uu ρ i x • v i} with ht
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) (I := 𝓘(ℝ, Zs n)) (t := t) (fun x => by
    intro v hv w hw a b ha hb hab hx
    have e1 := hv hx
    have e2 := hw hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib]
    calc m x = a • m x + b • m x := by rw [← add_smul, hab, one_smul]
      _ = _ := by
        congr 1
        · rw [e1, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
        · rw [e2, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _) (fun x => by
    by_cases hx : x ∈ closure O'
    · have hOx := hO.mem_nhds (h2 hx)
      obtain ⟨g, g1, g2⟩ := hloc x (by filter_upwards [hOx] with y hy using hm.contDiffAt (hO.mem_nhds hy)) (Eventually.of_forall h0)
      refine ⟨_, (Filter.eventually_all.2 g1).and g2, fun y i => g i y, fun y hy => ?_, fun y hy _ => hy.2⟩
      exact (contMDiffAt_iff_contDiffAt.2 (contDiffAt_pi.2 fun i => hy.1 i)).contMDiffWithinAt
    · exact ⟨_, isClosed_closure.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const, fun y hy h => absurd h hy⟩)
  have hgs : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 g.contMDiff
  exact ⟨fun i x => g x i, fun i => (contDiff_pi.1 hgs) i, O', hO', h1, fun x hx => hg x (subset_closure hx)⟩

/-- **Lemma 8.2** (quadruples). Fix `ρ₁, …, ρ₄ ∈ {1, q}`, and let `V` be the set of `(k₁, …, k₄)` with `∑ kᵢ = 0`, `|kᵢ| = ρᵢ`. A smooth function near `V`, on the space `∑ kᵢ = 0`, which vanishes on `V`
has the form `∑ (|kᵢ|² - ρᵢ²) mᵢ` near `V` with smooth `mᵢ`. (Rotation invariance is not needed.) -/
theorem lemma_8_2 [FiniteDimensional ℝ F] {ρ : Fin 4 → ℝ} (hρ : ∀ i, ρ i = 1 ∨ ρ i = q) {m : Zs 4 → F} {O : Set (Zs 4)} (hO : IsOpen O) (hV : Vr ρ ⊆ O) (hm : ContDiffOn ℝ ∞ m O) (h0 : ∀ x ∈ Vr ρ, m x = 0) :
    ∃ g : Fin 4 → Zs 4 → F, (∀ i, ContDiff ℝ ∞ (g i)) ∧ ∃ O' : Set (Zs 4), IsOpen O' ∧ Vr ρ ⊆ O' ∧ ∀ x ∈ O', m x = ∑ i, (‖x.1 i‖ ^ 2 - ρ i ^ 2) • g i x :=
  glob_div (fun _ h1 h2 => locDiv4 hρ h1 h2) hO hV hm h0
/-- **Lemma 8.2** (triples). -/
theorem lemma_8_2_triples [FiniteDimensional ℝ F] {ρ : Fin 3 → ℝ} (hρ : ∀ i, ρ i = 1 ∨ ρ i = q) {m : Zs 3 → F} {O : Set (Zs 3)} (hO : IsOpen O) (hV : Vr ρ ⊆ O) (hm : ContDiffOn ℝ ∞ m O) (h0 : ∀ x ∈ Vr ρ, m x = 0) :
    ∃ g : Fin 3 → Zs 3 → F, (∀ i, ContDiff ℝ ∞ (g i)) ∧ ∃ O' : Set (Zs 3), IsOpen O' ∧ Vr ρ ⊆ O' ∧ ∀ x ∈ O', m x = ∑ i, (‖x.1 i‖ ^ 2 - ρ i ^ 2) • g i x :=
  glob_div (fun _ h1 h2 => locDiv3 hρ h1 h2) hO hV hm h0
end
end Dodecagonal
