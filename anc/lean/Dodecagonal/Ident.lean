import Dodecagonal.Null

/-! # The certificate identity modulo functionals that vanish on the circles -/

universe u

namespace Dodecagonal
open MvPolynomial Cir

/-! ### The remainder terms -/
section rem
variable {Q : Type*} [CommRing Q] [Algebra ℝ Q]

lemma aeval_pow_sum {M : ℕ} {κ : ℕ → ℝ} {k : Polynomial ℝ} {α β : ℝ}
    (hk : k = ∑ m ∈ Finset.range M, Polynomial.C (κ m) * ((1 - Polynomial.C α * Polynomial.X) * (1 - Polynomial.C β * Polynomial.X)) ^ m) (τ : Q) :
    Polynomial.aeval τ k = ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ m) * ((1 - algebraMap ℝ Q α * τ) * (1 - algebraMap ℝ Q β * τ)) ^ m := by
  rw [hk, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X]

lemma rem_split {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ s s' ρ ρ' : Q} {M : ℕ} {κ : ℕ → ℝ} {k : Polynomial ℝ} {α β : ℝ}
    (hk : k = ∑ m ∈ Finset.range M, Polynomial.C (κ m) * ((1 - Polynomial.C α * Polynomial.X) * (1 - Polynomial.C β * Polynomial.X)) ^ m)
    (h1 : z₁ * w₁ = ρ) (h2 : z₂ * w₂ = ρ) (h3 : z₃ * w₃ = ρ') (h4 : z₄ * w₄ = ρ') (hs : ρ * s = 1) (hs' : ρ' * s' = 1)
    (hα : algebraMap ℝ Q α = algebraMap ℝ Q (1 / 2) ^ 2 * s) (hβ : algebraMap ℝ Q β = algebraMap ℝ Q (1 / 2) ^ 2 * s')
    (hz : z₁ + z₂ + z₃ + z₄ = 0) (hw : w₁ + w₂ + w₃ + w₄ = 0) :
    ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ m / 2) * RemM (s * s') (algebraMap ℝ Q (1 / 2)) z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ m
      = ∑ m ∈ Finset.range M, algebraMap ℝ Q (κ m / 2) * ((s ^ m * (algebraMap ℝ Q (1 / 2) * (z₁ - z₂)) ^ (2 * m)) * (s' ^ m * (algebraMap ℝ Q (1 / 2) * (w₃ - w₄)) ^ (2 * m))
          + (s ^ m * (algebraMap ℝ Q (1 / 2) * (w₁ - w₂)) ^ (2 * m)) * (s' ^ m * (algebraMap ℝ Q (1 / 2) * (z₃ - z₄)) ^ (2 * m)))
        - Polynomial.aeval ((z₁ + z₂) * (w₁ + w₂)) k := by
  rw [aeval_pow_sum hk, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hh : 2 * algebraMap ℝ Q (1 / 2) = 1 := half_eq
  have e : algebraMap ℝ Q (κ m) = algebraMap ℝ Q (κ m / 2) * 2 := by
    rw [← map_ofNat (algebraMap ℝ Q) 2, ← map_mul]; congr 1; ring
  rw [hα, hβ, e]
  generalize algebraMap ℝ Q (1 / 2) = h at *
  have a1 : h * (z₁ - z₂) * (h * (w₁ - w₂)) * s = 1 - h ^ 2 * s * ((z₁ + z₂) * (w₁ + w₂)) := by
    linear_combination 2 * h ^ 2 * s * h1 + 2 * h ^ 2 * s * h2 + 4 * h ^ 2 * hs + (2 * h + 1) * hh
  have a2 : h * (z₃ - z₄) * (h * (w₃ - w₄)) * s' = 1 - h ^ 2 * s' * ((z₁ + z₂) * (w₁ + w₂)) := by
    linear_combination 2 * h ^ 2 * s' * h3 + 2 * h ^ 2 * s' * h4 + 4 * h ^ 2 * hs' + (2 * h + 1) * hh - h ^ 2 * s' * (w₃ + w₄) * hz + h ^ 2 * s' * (z₁ + z₂) * hw
  rw [← a1, ← a2, RemM]
  simp only [mul_pow]; ring

end rem

namespace DiffTr
variable {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A)

/-- `2^(-2m) s^m (z₁ - z₂)^(2m)` -/
noncomputable def zp (s : ℝ) (e : Bool) (m : ℕ) : MvPolynomial (Fin 2 × Bool) ℂ :=
  algebraMap ℝ _ (s ^ m) * (algebraMap ℝ _ (1 / 2) * (X (0, e) - X (1, e))) ^ (2 * m)
/-- the angular momentum component `Z_m` (`e = false`) and its conjugate (`e = true`) -/
noncomputable def zm (s : ℝ) (e : Bool) (m : ℕ) (x y : A) : A := δ.act ![x, y] (zp s e m)
/-- the polynomial of the cross product -/
noncomputable def jp : MvPolynomial (Fin 2 × Bool) ℂ := X (0, true) * X (1, false) - X (0, false) * X (1, true)
/-- the cross product of the wave vectors -/
noncomputable def jj (x y : A) : A := δ.act ![x, y] jp

/-- the pair form with symbol `p - c² k` and the angular momentum components -/
noncomputable def BF (p k c : Polynomial ℝ) (M : ℕ) (κ : ℕ → ℝ) (s s' : ℝ) (f₁ f₂ f₃ f₄ : A) : ℂ :=
  δ.bl (p - c ^ 2 * k) (f₁ * f₂) (f₃ * f₄) + ∑ m ∈ Finset.range M, ((κ m / 2 : ℝ) : ℂ) *
    (δ.bl (c ^ 2) (δ.zm s false m f₁ f₂) (δ.zm s' true m f₃ f₄) + δ.bl (c ^ 2) (δ.zm s true m f₁ f₂) (δ.zm s' false m f₃ f₄))

/-- the symbol of `BF` -/
noncomputable def bfp (p k c : Polynomial ℝ) (M : ℕ) (κ : ℕ → ℝ) (s s' : ℝ) (i j l l' : Fin 4) : MvPolynomial (Fin 4 × Bool) ℂ :=
  Polynomial.aeval (tt i j) (p - c ^ 2 * k) + ∑ m ∈ Finset.range M, ((κ m / 2 : ℝ) : ℂ) •
    (Polynomial.aeval (tt i j) (c ^ 2) * pr i j (zp s false m) * pr l l' (zp s' true m) + Polynomial.aeval (tt i j) (c ^ 2) * pr i j (zp s true m) * pr l l' (zp s' false m))

lemma BF_eq (p k c : Polynomial ℝ) (M : ℕ) (κ : ℕ → ℝ) (s s' : ℝ) {i j l l' : Fin 4} (h : Function.Bijective (Sum.elim ![i, j] ![l, l'] : Fin 2 ⊕ Fin 2 → Fin 4)) (f : Fin 4 → A) :
    δ.BF p k c M κ s s' (f i) (f j) (f l) (f l') = δ.tr (δ.act f (bfp p k c M κ s s' i j l l')) := by
  rw [BF, bfp, map_add, map_add, map_sum, map_sum]
  congr 1
  · rw [← δ.act_pair (f i) (f j), ← δ.act_pair (f l) (f l'), δ.pf4 h, map_one, map_one, mul_one, mul_one]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [zm, zm, zm, zm, δ.pf4 h, δ.pf4 h, map_smul, map_smul, map_add, map_add, smul_eq_mul]
end DiffTr

section quot
open DiffTr
variable (ty : Fin 4 → Bool)

lemma real_smul_eq {n : ℕ} (c : ℝ) (m : MvPolynomial (Fin n × Bool) ℂ) : ((c : ℝ) : ℂ) • m = algebraMap ℝ _ c * m := by
  rw [smul_eq_C_mul]; rfl
lemma pr_alg {n : ℕ} (i j : Fin n) (c : ℝ) : pr i j (algebraMap ℝ _ c) = algebraMap ℝ _ c := (pr i j).commutes (c : ℂ)
lemma pr_X0 {n : ℕ} (i j : Fin n) (e : Bool) : pr i j (X (0, e)) = X (i, e) := by rw [pr, rename_X]; rfl
lemma pr_X1 {n : ℕ} (i j : Fin n) (e : Bool) : pr i j (X (1, e)) = X (j, e) := by rw [pr, rename_X]; rfl
lemma pr_zp {n : ℕ} (i j : Fin n) (s : ℝ) (e : Bool) (m : ℕ) : pr i j (zp s e m) = algebraMap ℝ _ (s ^ m) * (algebraMap ℝ _ (1 / 2) * (X (i, e) - X (j, e))) ^ (2 * m) := by
  simp only [zp, map_mul, map_pow, map_sub, pr_alg, pr_X0, pr_X1]
lemma pr_jp {n : ℕ} (i j : Fin n) : pr i j jp = X (i, true) * X (j, false) - X (i, false) * X (j, true) := by
  rw [jp, map_sub, map_mul, map_mul, pr_X0, pr_X1, pr_X0, pr_X1]
lemma qm_alg {n : ℕ} (ty : Fin n → Bool) (c : ℝ) : qm ty (algebraMap ℝ _ c) = algebraMap ℝ _ c := (qm ty).commutes c

lemma qm_bfp (p k c : Polynomial ℝ) (M : ℕ) (κ : ℕ → ℝ) {s s' ρ ρ' : ℝ} {α β : ℝ} {i j l l' : Fin 4}
    (hk : k = ∑ m ∈ Finset.range M, Polynomial.C (κ m) * ((1 - Polynomial.C α * Polynomial.X) * (1 - Polynomial.C β * Polynomial.X)) ^ m)
    (h1 : rsq (ty i) = ρ) (h2 : rsq (ty j) = ρ) (h3 : rsq (ty l) = ρ') (h4 : rsq (ty l') = ρ') (hs : ρ * s = 1) (hs' : ρ' * s' = 1)
    (hα : α = (1 / 2) ^ 2 * s) (hβ : β = (1 / 2) ^ 2 * s')
    (hz : qz ty i + qz ty j + qz ty l + qz ty l' = 0) (hw : qw ty i + qw ty j + qw ty l + qw ty l' = 0) :
    qm ty (bfp p k c M κ s s' i j l l') = Polynomial.aeval ((qz ty i + qz ty j) * (qw ty i + qw ty j)) p
      + Polynomial.aeval ((qz ty i + qz ty j) * (qw ty i + qw ty j)) (c ^ 2) * ∑ m ∈ Finset.range M, algebraMap ℝ _ (κ m / 2)
        * RemM (algebraMap ℝ _ s * algebraMap ℝ _ s') (algebraMap ℝ _ (1 / 2)) (qz ty i) (qz ty j) (qz ty l) (qz ty l') (qw ty i) (qw ty j) (qw ty l) (qw ty l') m := by
  rw [rem_split hk (s := algebraMap ℝ _ s) (s' := algebraMap ℝ _ s') (ρ := algebraMap ℝ _ ρ) (ρ' := algebraMap ℝ _ ρ') (by rw [qzw, h1]) (by rw [qzw, h2]) (by rw [qzw, h3]) (by rw [qzw, h4])
    (by rw [← map_mul, hs, map_one]) (by rw [← map_mul, hs', map_one]) (by rw [← map_pow, ← map_mul, hα]) (by rw [← map_pow, ← map_mul, hβ]) hz hw]
  rw [bfp, map_add, map_sum, qm_aeval, qm_tt]
  have e : ∀ m, qm ty (((κ m / 2 : ℝ) : ℂ) • (Polynomial.aeval (tt i j) (c ^ 2) * pr i j (zp s false m) * pr l l' (zp s' true m) + Polynomial.aeval (tt i j) (c ^ 2) * pr i j (zp s true m) * pr l l' (zp s' false m)))
      = Polynomial.aeval ((qz ty i + qz ty j) * (qw ty i + qw ty j)) (c ^ 2) * (algebraMap ℝ _ (κ m / 2) * ((algebraMap ℝ _ s ^ m * (algebraMap ℝ _ (1 / 2) * (qz ty i - qz ty j)) ^ (2 * m)) * (algebraMap ℝ _ s' ^ m * (algebraMap ℝ _ (1 / 2) * (qw ty l - qw ty l')) ^ (2 * m))
          + (algebraMap ℝ _ s ^ m * (algebraMap ℝ _ (1 / 2) * (qw ty i - qw ty j)) ^ (2 * m)) * (algebraMap ℝ _ s' ^ m * (algebraMap ℝ _ (1 / 2) * (qz ty l - qz ty l')) ^ (2 * m)))) := by
    intro m
    rw [real_smul_eq, map_mul, map_add, map_mul, map_mul, map_mul, map_mul, qm_aeval, qm_tt, qm_alg]
    have ez : ∀ (a b : Fin 4) (σ : ℝ), qm ty (pr a b (zp σ false m)) = algebraMap ℝ _ σ ^ m * (algebraMap ℝ _ (1 / 2) * (qz ty a - qz ty b)) ^ (2 * m) := fun a b σ => by
      simp only [pr_zp, map_mul, map_pow, map_sub, qm_alg]; rfl
    have ew : ∀ (a b : Fin 4) (σ : ℝ), qm ty (pr a b (zp σ true m)) = algebraMap ℝ _ σ ^ m * (algebraMap ℝ _ (1 / 2) * (qw ty a - qw ty b)) ^ (2 * m) := fun a b σ => by
      simp only [pr_zp, map_mul, map_pow, map_sub, qm_alg]; rfl
    rw [ez, ez, ew, ew]; ring
  rw [Finset.sum_congr rfl fun m _ => e m, ← Finset.mul_sum, map_sub, map_mul]
  ring


lemma ideal_of {n : ℕ} {ty : Fin n → Bool} {m : MvPolynomial (Fin n × Bool) ℂ} {c : ℝ} (h : qm ty m = algebraMap ℝ _ c) : m - algebraMap ℝ _ c ∈ cirIdeal (fun i => rsq (ty i)) := by
  rw [← qm_zero, map_sub, h, qm_alg, sub_self]
lemma act_alg {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A) {n : ℕ} (f : Fin n → A) (c : ℝ) : δ.act f (algebraMap ℝ _ c) = (c : ℂ) • ∏ i, f i := by
  have : (algebraMap ℝ (MvPolynomial (Fin n × Bool) ℂ) c) = (c : ℂ) • 1 := by rw [real_smul_eq, mul_one]
  rw [this, map_smul, δ.act_one]

lemma nul4 {ty : Fin 4 → Bool} {m : MvPolynomial (Fin 4 × Bool) ℂ} {c : ℝ} (h : qm ty m = algebraMap ℝ _ c) :
    NulN.{u} 4 (fun _ _ _ δ a b => δ.tr (δ.act (fun i => cond (ty i) b a) m) - c * δ.tr (cond (ty 0) b a * cond (ty 1) b a * cond (ty 2) b a * cond (ty 3) b a)) :=
  (NulN.form ty (ideal_of h)).congr fun A _ _ δ a b => by
    rw [map_sub, map_sub, act_alg, map_smul, smul_eq_mul, Fin.prod_univ_four]

variable {L T : ℝ} (Ce : Cert L T)

lemma rsq_f : rsq false = 1 := rfl
lemma rsq_t : rsq true = rr := rfl
lemma qzw1 {n : ℕ} {ty : Fin n → Bool} {i : Fin n} (h : ty i = false) : qz ty i * qw ty i = 1 := by rw [qzw, h, rsq_f, map_one]
lemma qzwr {n : ℕ} {ty : Fin n → Bool} {i : Fin n} (h : ty i = true) : qz ty i * qw ty i = algebraMap ℝ _ rr := by rw [qzw, h, rsq_t]
lemma qz4 (ty : Fin 4 → Bool) : qz ty 0 + qz ty 1 + qz ty 2 + qz ty 3 = 0 := by rw [← Fin.sum_univ_four, qz_sum]
lemma qw4 (ty : Fin 4 → Bool) : qw ty 0 + qw ty 1 + qw ty 2 + qw ty 3 = 0 := by rw [← Fin.sum_univ_four, qw_sum]

lemma nul_aaaa : NulN.{u} 4 (fun _ _ _ δ a _ => 3 * δ.BF Ce.p1 Ce.k1 Ce.c Ce.M Ce.κ1 1 1 a a a a - T * δ.tr (a * a * a * a)) := by
  set ty : Fin 4 → Bool := ![false, false, false, false]
  have hz := qz4 ty
  have hw := qw4 ty
  have h := Ce.id1 (Qt ty) (qz ty 0) (qz ty 1) (qz ty 2) (qz ty 3) (qw ty 0) (qw ty 1) (qw ty 2) (qw ty 3) (qzw1 rfl) (qzw1 rfl) (qzw1 rfl) (qzw1 rfl) hz hw
  have e : ∀ {i j l l' : Fin 4}, ty i = false → ty j = false → ty l = false → ty l' = false → _ → _ → _ := fun {i j l l'} h1 h2 h3 h4 h5 h6 =>
    qm_bfp ty Ce.p1 Ce.k1 Ce.c Ce.M Ce.κ1 (s := 1) (s' := 1) (ρ := 1) (ρ' := 1) (i := i) (j := j) (l := l) (l' := l') Ce.hk1 (by rw [h1, rsq_f]) (by rw [h2, rsq_f]) (by rw [h3, rsq_f]) (by rw [h4, rsq_f])
      (one_mul _) (one_mul _) (by norm_num) (by norm_num) h5 h6
  have e1 := e (i := 0) (j := 1) (l := 2) (l' := 3) rfl rfl rfl rfl hz hw
  have e2 := e (i := 0) (j := 2) (l := 1) (l' := 3) rfl rfl rfl rfl (by linear_combination hz) (by linear_combination hw)
  have e3 := e (i := 0) (j := 3) (l := 1) (l' := 2) rfl rfl rfl rfl (by linear_combination hz) (by linear_combination hw)
  simp only [map_one, mul_one] at e1 e2 e3
  have key : qm ty (bfp Ce.p1 Ce.k1 Ce.c Ce.M Ce.κ1 1 1 0 1 2 3 + bfp Ce.p1 Ce.k1 Ce.c Ce.M Ce.κ1 1 1 0 2 1 3 + bfp Ce.p1 Ce.k1 Ce.c Ce.M Ce.κ1 1 1 0 3 1 2) = algebraMap ℝ _ T := by
    rw [map_add, map_add, e1, e2, e3, ← h]; ring
  refine (nul4 key).congr fun A _ _ δ a b => ?_
  rw [map_add, map_add, map_add, map_add, ← δ.BF_eq _ _ _ _ _ _ _ (by decide), ← δ.BF_eq _ _ _ _ _ _ _ (by decide), ← δ.BF_eq _ _ _ _ _ _ _ (by decide)]
  change _ = δ.BF Ce.p1 Ce.k1 Ce.c Ce.M Ce.κ1 1 1 a a a a + δ.BF Ce.p1 Ce.k1 Ce.c Ce.M Ce.κ1 1 1 a a a a + δ.BF Ce.p1 Ce.k1 Ce.c Ce.M Ce.κ1 1 1 a a a a - T * δ.tr (a * a * a * a)
  ring

lemma nul_bbbb : NulN.{u} 4 (fun _ _ _ δ _ b => 3 * δ.BF Ce.pq Ce.kq Ce.c Ce.M Ce.κq (1 / rr) (1 / rr) b b b b - T * δ.tr (b * b * b * b)) := by
  set ty : Fin 4 → Bool := ![true, true, true, true]
  have hz := qz4 ty
  have hw := qw4 ty
  have hr := rr_pos
  have h := Ce.idq (Qt ty) (qz ty 0) (qz ty 1) (qz ty 2) (qz ty 3) (qw ty 0) (qw ty 1) (qw ty 2) (qw ty 3) (qzwr rfl) (qzwr rfl) (qzwr rfl) (qzwr rfl) hz hw
  have e : ∀ {i j l l' : Fin 4}, ty i = true → ty j = true → ty l = true → ty l' = true → _ → _ → _ := fun {i j l l'} h1 h2 h3 h4 h5 h6 =>
    qm_bfp ty Ce.pq Ce.kq Ce.c Ce.M Ce.κq (s := 1 / rr) (s' := 1 / rr) (ρ := rr) (ρ' := rr) (i := i) (j := j) (l := l) (l' := l') Ce.hkq (by rw [h1, rsq_t]) (by rw [h2, rsq_t]) (by rw [h3, rsq_t]) (by rw [h4, rsq_t])
      (mul_one_div_cancel hr.ne') (mul_one_div_cancel hr.ne') (by field_simp; norm_num) (by field_simp; norm_num) h5 h6
  have e1 := e (i := 0) (j := 1) (l := 2) (l' := 3) rfl rfl rfl rfl hz hw
  have e2 := e (i := 0) (j := 2) (l := 1) (l' := 3) rfl rfl rfl rfl (by linear_combination hz) (by linear_combination hw)
  have e3 := e (i := 0) (j := 3) (l := 1) (l' := 2) rfl rfl rfl rfl (by linear_combination hz) (by linear_combination hw)
  rw [← sq] at e1 e2 e3
  have key : qm ty (bfp Ce.pq Ce.kq Ce.c Ce.M Ce.κq (1 / rr) (1 / rr) 0 1 2 3 + bfp Ce.pq Ce.kq Ce.c Ce.M Ce.κq (1 / rr) (1 / rr) 0 2 1 3 + bfp Ce.pq Ce.kq Ce.c Ce.M Ce.κq (1 / rr) (1 / rr) 0 3 1 2) = algebraMap ℝ _ T := by
    rw [map_add, map_add, e1, e2, e3, ← h]; ring
  refine (nul4 key).congr fun A _ _ δ a b => ?_
  rw [map_add, map_add, map_add, map_add, ← δ.BF_eq _ _ _ _ _ _ _ (by decide), ← δ.BF_eq _ _ _ _ _ _ _ (by decide), ← δ.BF_eq _ _ _ _ _ _ _ (by decide)]
  change _ = δ.BF Ce.pq Ce.kq Ce.c Ce.M Ce.κq (1 / rr) (1 / rr) b b b b + δ.BF Ce.pq Ce.kq Ce.c Ce.M Ce.κq (1 / rr) (1 / rr) b b b b + δ.BF Ce.pq Ce.kq Ce.c Ce.M Ce.κq (1 / rr) (1 / rr) b b b b - T * δ.tr (b * b * b * b)
  ring

/-- the symbol of `E[(p(-Δ) f_i f_j) f_l f_l']` -/
lemma bl_prod {A : Type*} [CommRing A] [Algebra ℂ A] (δ : DiffTr A) {i j l l' : Fin 4} (h : Function.Bijective (Sum.elim ![i, j] ![l, l'] : Fin 2 ⊕ Fin 2 → Fin 4)) (f : Fin 4 → A) (F : Polynomial ℝ) :
    δ.bl F (f i * f j) (f l * f l') = δ.tr (δ.act f (Polynomial.aeval (tt i j) F)) := by
  rw [← δ.act_pair (f i) (f j), ← δ.act_pair (f l) (f l'), δ.pf4 h, map_one, map_one, mul_one, mul_one]

lemma nul_aaab : NulN.{u} 4 (fun _ _ _ δ a b => 3 * δ.bl Ce.pA (a * a) (a * b) - T * δ.tr (a * a * a * b)) := by
  set ty : Fin 4 → Bool := ![false, false, false, true]
  have hz := qz4 ty
  have hw := qw4 ty
  have h := Ce.idA (Qt ty) (qz ty 0) (qz ty 1) (qz ty 2) (qz ty 3) (qw ty 0) (qw ty 1) (qw ty 2) (qw ty 3) (qzw1 rfl) (qzw1 rfl) (qzw1 rfl) (qzwr rfl) hz hw
  have key : qm ty (Polynomial.aeval (tt 0 1) Ce.pA + Polynomial.aeval (tt 0 2) Ce.pA + Polynomial.aeval (tt 1 2) Ce.pA) = algebraMap ℝ _ T := by
    rw [map_add, map_add, qm_aeval, qm_aeval, qm_aeval, qm_tt, qm_tt, qm_tt, h]
  refine (nul4 key).congr fun A _ _ δ a b => ?_
  rw [map_add, map_add, map_add, map_add, ← bl_prod δ (i := 0) (j := 1) (l := 2) (l' := 3) (by decide), ← bl_prod δ (i := 0) (j := 2) (l := 1) (l' := 3) (by decide), ← bl_prod δ (i := 1) (j := 2) (l := 0) (l' := 3) (by decide)]
  change _ = δ.bl Ce.pA (a * a) (a * b) + δ.bl Ce.pA (a * a) (a * b) + δ.bl Ce.pA (a * a) (a * b) - T * δ.tr (a * a * a * b)
  ring

lemma nul_bbba : NulN.{u} 4 (fun _ _ _ δ a b => 3 * δ.bl Ce.pB (b * b) (b * a) - T * δ.tr (b * b * b * a)) := by
  set ty : Fin 4 → Bool := ![true, true, true, false]
  have hz := qz4 ty
  have hw := qw4 ty
  have h := Ce.idB (Qt ty) (qz ty 0) (qz ty 1) (qz ty 2) (qz ty 3) (qw ty 0) (qw ty 1) (qw ty 2) (qw ty 3) (qzwr rfl) (qzwr rfl) (qzwr rfl) (qzw1 rfl) hz hw
  have key : qm ty (Polynomial.aeval (tt 0 1) Ce.pB + Polynomial.aeval (tt 0 2) Ce.pB + Polynomial.aeval (tt 1 2) Ce.pB) = algebraMap ℝ _ T := by
    rw [map_add, map_add, qm_aeval, qm_aeval, qm_aeval, qm_tt, qm_tt, qm_tt, h]
  refine (nul4 key).congr fun A _ _ δ a b => ?_
  rw [map_add, map_add, map_add, map_add, ← bl_prod δ (i := 0) (j := 1) (l := 2) (l' := 3) (by decide), ← bl_prod δ (i := 0) (j := 2) (l := 1) (l' := 3) (by decide), ← bl_prod δ (i := 1) (j := 2) (l := 0) (l' := 3) (by decide)]
  change _ = δ.bl Ce.pB (b * b) (b * a) + δ.bl Ce.pB (b * b) (b * a) + δ.bl Ce.pB (b * b) (b * a) - T * δ.tr (b * b * b * a)
  ring

lemma nul_aabb : NulN.{u} 4 (fun _ _ _ δ a b => δ.BF Ce.pC Ce.km Ce.c Ce.M Ce.κm 1 (1 / rr) a a b b + 2 * δ.bl Ce.pS (a * b) (a * b) - 1 / 2 * δ.bl Ce.pδ (δ.jj a b) (δ.jj a b)
    - T * δ.tr (a * a * b * b)) := by
  set ty : Fin 4 → Bool := ![false, false, true, true]
  have hz := qz4 ty
  have hw := qw4 ty
  have hr := rr_pos
  have h := Ce.idm (Qt ty) (qz ty 0) (qz ty 1) (qz ty 2) (qz ty 3) (qw ty 0) (qw ty 1) (qw ty 2) (qw ty 3) (qzw1 rfl) (qzw1 rfl) (qzwr rfl) (qzwr rfl) hz hw
  have e1 := qm_bfp ty Ce.pC Ce.km Ce.c Ce.M Ce.κm (s := 1) (s' := 1 / rr) (ρ := 1) (ρ' := rr) (i := 0) (j := 1) (l := 2) (l' := 3) Ce.hkm rfl rfl rfl rfl
      (one_mul _) (mul_one_div_cancel hr.ne') (by norm_num) (by field_simp; norm_num) hz hw
  rw [map_one, one_mul] at e1
  have key : qm ty (bfp Ce.pC Ce.km Ce.c Ce.M Ce.κm 1 (1 / rr) 0 1 2 3 + Polynomial.aeval (tt 0 2) Ce.pS + Polynomial.aeval (tt 0 3) Ce.pS
      - algebraMap ℝ _ (1 / 4) * (Polynomial.aeval (tt 0 2) Ce.pδ * pr 0 2 jp * pr 1 3 jp) - algebraMap ℝ _ (1 / 4) * (Polynomial.aeval (tt 0 3) Ce.pδ * pr 0 3 jp * pr 1 2 jp)) = algebraMap ℝ _ T := by
    have ej : ∀ i j : Fin 4, qm ty (pr i j jp) = qw ty i * qz ty j - qz ty i * qw ty j := fun i j => by
      rw [pr_jp, map_sub, map_mul, map_mul]; rfl
    simp only [map_add, map_sub, map_mul, qm_aeval, qm_tt, e1, ej, qm_alg]
    linear_combination h
  refine (nul4 key).congr fun A _ _ δ a b => ?_
  rw [← real_smul_eq, ← real_smul_eq]
  simp only [map_add, map_sub, map_smul]
  rw [← δ.BF_eq _ _ _ _ _ _ _ (by decide), ← bl_prod δ (i := 0) (j := 2) (l := 1) (l' := 3) (by decide), ← bl_prod δ (i := 0) (j := 3) (l := 1) (l' := 2) (by decide), ← δ.pf4 (by decide), ← δ.pf4 (by decide)]
  change _ = δ.BF Ce.pC Ce.km Ce.c Ce.M Ce.κm 1 (1 / rr) a a b b + δ.bl Ce.pS (a * b) (a * b) + δ.bl Ce.pS (a * b) (a * b)
    - (((1 / 4 : ℝ) : ℂ) * δ.bl Ce.pδ (δ.jj a b) (δ.jj a b)) - (((1 / 4 : ℝ) : ℂ) * δ.bl Ce.pδ (δ.jj a b) (δ.jj a b)) - T * δ.tr (a * a * b * b)
  push_cast; ring

lemma nul3 (t₀ t₁ t₂ : Bool) (F : Polynomial ℝ) : NulN.{u} 3 (fun _ _ _ δ a b => δ.bl F (cond t₀ b a) (cond t₁ b a * cond t₂ b a) - (F.eval (rsq t₀) : ℝ) * δ.tr (cond t₀ b a * cond t₁ b a * cond t₂ b a)) := by
  set ty : Fin 3 → Bool := ![t₀, t₁, t₂]
  have key : qm ty (Polynomial.aeval (X (0, false) * X (0, true)) F) = algebraMap ℝ _ (F.eval (rsq t₀)) := by
    rw [qm_aeval, map_mul]
    change Polynomial.aeval (qz ty 0 * qw ty 0) F = _
    rw [qzw, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]; rfl
  refine (NulN.form ty (ideal_of key)).congr fun A _ _ δ a b => ?_
  rw [map_sub, map_sub, act_alg, map_smul, smul_eq_mul, Fin.prod_univ_three, ← δ.pf3]; rfl
lemma nul2 (t₀ t₁ : Bool) (F : Polynomial ℝ) : Nul.{u} (fun _ _ _ δ a b => δ.bl F (cond t₀ b a) (cond t₁ b a) - (F.eval (rsq t₀) : ℝ) * δ.tr (cond t₀ b a * cond t₁ b a)) := by
  set ty : Fin 2 → Bool := ![t₀, t₁]
  have key : qm ty (Polynomial.aeval (X (0, false) * X (0, true)) F) = algebraMap ℝ _ (F.eval (rsq t₀)) := by
    rw [qm_aeval, map_mul]
    change Polynomial.aeval (qz ty 0 * qw ty 0) F = _
    rw [qzw, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]; rfl
  refine (Nul.form ty (ideal_of key) (by norm_num)).congr fun A _ _ δ a b => ?_
  rw [map_sub, map_sub, act_alg, map_smul, smul_eq_mul, Fin.prod_univ_two, ← δ.pf2]; rfl
lemma nul_ab : Nul.{u} (fun _ _ _ δ a b => δ.tr (a * b)) := by
  set ty : Fin 2 → Bool := ![false, true]
  have key : qm ty (algebraMap ℝ _ (rr - 1)) = algebraMap ℝ _ 0 := by
    have hz := qz_sum ty
    have hw := qw_sum ty
    rw [Fin.sum_univ_two] at hz hw
    rw [qm_alg, map_zero, map_sub, map_one, ← qzwr (ty := ty) (i := 1) rfl, ← qzw1 (ty := ty) (i := 0) rfl]
    linear_combination qw ty 1 * hz - qz ty 0 * hw
  have hr : ((rr - 1 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < rr - 1 := by unfold rr; nlinarith [Real.sqrt_nonneg 3]
    exact_mod_cast this.ne'
  refine ((Nul.form ty (ideal_of key) (by norm_num)).smul (((rr - 1 : ℝ) : ℂ)⁻¹)).congr fun A _ _ δ a b => ?_
  rw [map_sub, map_sub, act_alg, act_alg, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Fin.prod_univ_two]
  change _ = _ * (_ * δ.tr (a * b) - _)
  push_cast at hr ⊢
  field_simp; ring

end quot
end Dodecagonal
