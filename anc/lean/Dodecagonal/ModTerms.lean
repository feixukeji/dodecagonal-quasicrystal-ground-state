import Dodecagonal.ModSquare
import Dodecagonal.ModCover

/-! # The terms of `4u³ - 3u²`, sorted by their frequencies -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Rep OneStar
open scoped SchwartzMap InnerProductSpace ENNReal

lemma Fam.Sml.sum {ι : Type*} {s : ι → Sys.{u}} {x : ι → ℝ} {κ : Type*} (T : Finset κ) (F : κ → Fam s) (h : ∀ i ∈ T, Fam.Sml x (F i)) : Fam.Sml x (∑ i ∈ T, F i) :=
  Finset.sum_induction F (Fam.Sml x) Fam.Sml.add Fam.Sml.zero h
lemma Fam.wave_sum {ι : Type*} {s : ι → Sys.{u}} {κ : Type*} (T : Finset κ) (F : κ → Fam s) (c : ℂ) :
    Fam.dZ (Fam.dW (∑ i ∈ T, F i)) - c • ∑ i ∈ T, F i = ∑ i ∈ T, (Fam.dZ (Fam.dW (F i)) - c • F i) := by
  funext D
  simp only [Fam.dZ, Fam.dW, Fam.dd, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, map_sum, Finset.sum_sub_distrib, Finset.smul_sum]

namespace Dat
variable {M t₁ : ℝ}

/-- the products of `n` components with total frequency `s` -/
noncomputable def Pn (M t₁ : ℝ) (n : ℕ) (s : IV) : Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys) :=
  ∑ d ∈ Finset.univ.filter (fun d : Fin n → Fin 24 => ∑ j, Dvec (d j) = s), ∏ j, Vr M t₁ (d j)
/-- their conjugates -/
noncomputable def Pm (M t₁ : ℝ) (n : ℕ) (s : IV) : Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys) :=
  ∑ d ∈ Finset.univ.filter (fun d : Fin n → Fin 24 => ∑ j, Dvec (d j) = s), ∏ j, Vr M t₁ (negI (d j))

lemma val_usum {κ : Type*} (T : Finset κ) (F : κ → Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys)) : (∑ i ∈ T, F i).1 = ∑ i ∈ T, (F i).1 :=
  map_sum (Fam.UA (Dat.sys : Dat.{u} M t₁ → Sys)).val F T
lemma Pn_val (n : ℕ) (s : IV) (D : Dat.{u} M t₁) : (Pn M t₁ n s).1 D = ∑ d ∈ Finset.univ.filter (fun d : Fin n → Fin 24 => ∑ j, Dvec (d j) = s), ∏ j, V M t₁ (d j) D := by
  rw [Pn, val_usum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fam.val_prod, Finset.prod_apply]; rfl
lemma Pm_val (n : ℕ) (s : IV) (D : Dat.{u} M t₁) : (Pm M t₁ n s).1 D = ∑ d ∈ Finset.univ.filter (fun d : Fin n → Fin 24 => ∑ j, Dvec (d j) = s), ∏ j, V M t₁ (negI (d j)) D := by
  rw [Pm, val_usum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fam.val_prod, Finset.prod_apply]; rfl
lemma cj_zero {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] : cj (0 : smAlg Ω) = 0 := Subtype.ext (funext fun ω => map_zero _)
lemma cj_sum {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] {κ : Type*} (T : Finset κ) (f : κ → smAlg Ω) : cj (∑ i ∈ T, f i) = ∑ i ∈ T, cj (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact cj_zero
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cj_add, ih]
lemma Pn_cj (n : ℕ) (s : IV) (D : Dat.{u} M t₁) : cj ((Pn M t₁ n s).1 D) = (Pm M t₁ n s).1 D := by
  rw [Pn_val, Pm_val, cj_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [cj_prod]
  exact Finset.prod_congr rfl fun j _ => V_cj _ _

lemma qk_Pn {x : Dat.{u} M t₁ → ℝ} (h : ChRel fun j => Fam.qk x (Vr M t₁ j)) (n : ℕ) (s : IV) : Fam.qk x (Pn M t₁ n s) = (cnt n s : Fam.QR _ x) * (h.ch s : Fam.QR _ x) := by
  have h1 : ∀ d ∈ Finset.univ.filter (fun d : Fin n → Fin 24 => ∑ j, Dvec (d j) = s), Fam.qk x (∏ j, Vr M t₁ (d j)) = (h.ch s : Fam.QR _ x) := fun d hd => by
    rw [map_prod, ← (Finset.mem_filter.1 hd).2]; exact h.prod_eq d
  rw [Pn, map_sum, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; rfl
lemma qk_Pm {x : Dat.{u} M t₁ → ℝ} (h : ChRel fun j => Fam.qk x (Vr M t₁ j)) (n : ℕ) (s : IV) : Fam.qk x (Pm M t₁ n s) = (cnt n s : Fam.QR _ x) * (h.ch (-s) : Fam.QR _ x) := by
  have h1 : ∀ d ∈ Finset.univ.filter (fun d : Fin n → Fin 24 => ∑ j, Dvec (d j) = s), Fam.qk x (∏ j, Vr M t₁ (negI (d j))) = (h.ch (-s) : Fam.QR _ x) := fun d hd => by
    have e : -s = ∑ j, Dvec (negI (d j)) := by
      rw [← (Finset.mem_filter.1 hd).2, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => (Dvec_negI _).symm
    rw [map_prod, e]; exact h.prod_eq fun j => negI (d j)
  rw [Pm, map_sum, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; rfl

lemma mean_le (P : Sys.{u}) (f : smAlg P.Ω) : ‖meanL P.P f‖ ≤ n2 P.P f := by
  have h1 : meanL P.P f = ⟪cl P.P (1 : smAlg P.Ω), cl P.P f⟫_ℂ := by rw [inner_cl, cj_one, one_mul]
  have h2 : ‖cl P.P (1 : smAlg P.Ω)‖ = 1 := by
    rw [← n2_cl, n2]
    have : ∀ ω : P.Ω, ‖(1 : smAlg P.Ω).1 ω‖ ^ 2 = 1 := fun ω => by change ‖(1 : ℂ)‖ ^ 2 = 1; simp
    simp [this]
  rw [h1, n2_cl]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [h2, one_mul]

/-- the means of products of two terms -/
lemma mean_PP (m n : ℕ) (s : IV) : ∃ K, 0 ≤ K ∧ ∀ D : Dat.{u} M t₁, ‖meanL D.sys.P (cj ((Pn M t₁ m s).1 D) * (Pn M t₁ n s).1 D) - (cnt m s * cnt n s : ℂ)‖ ≤ K * √D.X := by
  have h := chRelX (M := M) (t₁ := t₁)
  have h1 : Fam.qk (fun D : Dat.{u} M t₁ => √D.X) (Pm M t₁ m s * Pn M t₁ n s) = Fam.qk (fun D : Dat.{u} M t₁ => √D.X) (algebraMap ℂ _ (cnt m s * cnt n s : ℂ)) := by
    rw [map_mul, qk_Pm h, qk_Pn h, AlgHom.commutes, h.ch_neg, map_mul, map_natCast, map_natCast]
    have := (h.ch s).inv_mul
    linear_combination ((cnt m s : Fam.QR _ _) * (cnt n s : Fam.QR _ _)) * this
  obtain ⟨K, hK⟩ := ((Fam.qk_eq.1 h1) 0).zero
  refine ⟨|K|, abs_nonneg K, fun D => ?_⟩
  have e : meanL D.sys.P (cj ((Pn M t₁ m s).1 D) * (Pn M t₁ n s).1 D) - (cnt m s * cnt n s : ℂ)
      = meanL D.sys.P ((Pm M t₁ m s * Pn M t₁ n s - algebraMap ℂ (Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys)) (cnt m s * cnt n s : ℂ)).1 D) := by
    have e1 : (Pm M t₁ m s * Pn M t₁ n s - algebraMap ℂ (Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys)) (cnt m s * cnt n s : ℂ)).1 D
        = (Pm M t₁ m s).1 D * (Pn M t₁ n s).1 D - (cnt m s * cnt n s : ℂ) • (1 : smAlg D.sys.Ω) := by
      rw [← Algebra.algebraMap_eq_smul_one]; rfl
    have e2 : meanL D.sys.P (1 : smAlg D.sys.Ω) = 1 := by change ∫ _ω, (1 : ℂ) ∂D.sys.P = 1; simp
    rw [e1, map_sub, map_smul, e2, Pn_cj, smul_eq_mul, mul_one]
  rw [e]
  exact ((mean_le D.sys _).trans (hK D)).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg _))

/-- the term of `4u³ - 3u²` with frequency `s` -/
noncomputable def Gs (D : Dat.{u} M t₁) (s : IV) : smAlg D.sys.Ω :=
  ((4 * D.t ^ 3 : ℝ) : ℂ) • (Pn M t₁ 3 s).1 D + ((-3 * D.t ^ 2 : ℝ) : ℂ) • (Pn M t₁ 2 s).1 D

lemma t_le (D : Dat.{u} M t₁) : D.t ≤ 1 := D.ht'.trans (by norm_num)

/-- the mean square of a term is its value for the exact quasicrystal, up to an error -/
theorem Gs_sq (s : IV) : ∃ K, 0 ≤ K ∧ ∀ D : Dat.{u} M t₁, n2 D.sys.P (D.Gs s) ^ 2 ≤ gco D.t s ^ 2 + K * √D.X := by
  obtain ⟨K1, k1, h1⟩ := mean_PP (M := M) (t₁ := t₁) 3 3 s
  obtain ⟨K2, k2, h2⟩ := mean_PP (M := M) (t₁ := t₁) 3 2 s
  obtain ⟨K3, k3, h3⟩ := mean_PP (M := M) (t₁ := t₁) 2 3 s
  obtain ⟨K4, k4, h4⟩ := mean_PP (M := M) (t₁ := t₁) 2 2 s
  refine ⟨16 * K1 + 12 * K2 + 12 * K3 + 9 * K4, by positivity, fun D => ?_⟩
  have g1 := h1 D
  have g2 := h2 D
  have g3 := h3 D
  have g4 := h4 D
  have ht := D.t_pos'.le
  have ht1 := D.t_le
  set a := meanL D.sys.P (cj ((Pn M t₁ 3 s).1 D) * (Pn M t₁ 3 s).1 D)
  set b := meanL D.sys.P (cj ((Pn M t₁ 3 s).1 D) * (Pn M t₁ 2 s).1 D)
  set c := meanL D.sys.P (cj ((Pn M t₁ 2 s).1 D) * (Pn M t₁ 3 s).1 D)
  set d := meanL D.sys.P (cj ((Pn M t₁ 2 s).1 D) * (Pn M t₁ 2 s).1 D)
  have e : ((n2 D.sys.P (D.Gs s) ^ 2 : ℝ) : ℂ) = ((4 * D.t ^ 3 : ℝ) : ℂ) ^ 2 * a + ((4 * D.t ^ 3 : ℝ) : ℂ) * ((-3 * D.t ^ 2 : ℝ) : ℂ) * b
      + ((-3 * D.t ^ 2 : ℝ) : ℂ) * ((4 * D.t ^ 3 : ℝ) : ℂ) * c + ((-3 * D.t ^ 2 : ℝ) : ℂ) ^ 2 * d := by
    have h5 : ((n2 D.sys.P (D.Gs s) ^ 2 : ℝ) : ℂ) = ⟪cl D.sys.P (D.Gs s), cl D.sys.P (D.Gs s)⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, ← n2_cl]; push_cast; rfl
    rw [h5, inner_cl, Gs, cj_add, cj_smul, cj_smul, conj_ofReal, conj_ofReal]
    have h6 : ∀ (p r : ℂ) (F G F' G' : smAlg D.sys.Ω), (p • F + r • G) * (p • F' + r • G') = p ^ 2 • (F * F') + (p * r) • (F * G') + (r * p) • (G * F') + r ^ 2 • (G * G') := by
      intro p r F G F' G'
      simp only [Algebra.smul_def, map_mul, map_pow]; ring
    rw [h6, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]; rfl
  have e2 : ((n2 D.sys.P (D.Gs s) ^ 2 - gco D.t s ^ 2 : ℝ) : ℂ) = ((16 * D.t ^ 6 : ℝ) : ℂ) * (a - (cnt 3 s * cnt 3 s : ℂ)) + ((-12 * D.t ^ 5 : ℝ) : ℂ) * (b - (cnt 3 s * cnt 2 s : ℂ))
      + ((-12 * D.t ^ 5 : ℝ) : ℂ) * (c - (cnt 2 s * cnt 3 s : ℂ)) + ((9 * D.t ^ 4 : ℝ) : ℂ) * (d - (cnt 2 s * cnt 2 s : ℂ)) := by
    rw [ofReal_sub, e, gco, cnt_two, cnt_three]; push_cast; ring
  have x0 := Real.sqrt_nonneg D.X
  have p4 : D.t ^ 4 ≤ 1 := pow_le_one₀ ht ht1
  have p5 : D.t ^ 5 ≤ 1 := pow_le_one₀ ht ht1
  have p6 : D.t ^ 6 ≤ 1 := pow_le_one₀ ht ht1
  have st : ∀ (r B K : ℝ) (z : ℂ), |r| ≤ B → 0 ≤ K → ‖z‖ ≤ K * √D.X → ‖(r : ℂ) * z‖ ≤ B * K * √D.X := fun r B K z h6 h7 h8 => by
    rw [norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul h6 h8 (norm_nonneg _) ((abs_nonneg _).trans h6)
  have q1 := st (16 * D.t ^ 6) 16 K1 _ (by rw [abs_of_nonneg (by positivity)]; linarith) k1 g1
  have q2 := st (-12 * D.t ^ 5) 12 K2 _ (by rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]; linarith) k2 g2
  have q3 := st (-12 * D.t ^ 5) 12 K3 _ (by rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]; linarith) k3 g3
  have q4 := st (9 * D.t ^ 4) 9 K4 _ (by rw [abs_of_nonneg (by positivity)]; linarith) k4 g4
  have h7 : |n2 D.sys.P (D.Gs s) ^ 2 - gco D.t s ^ 2| ≤ 16 * K1 * √D.X + 12 * K2 * √D.X + 12 * K3 * √D.X + 9 * K4 * √D.X := by
    rw [← Real.norm_eq_abs, ← norm_real, e2]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add q1 q2)) q3)) q4)
  have := le_abs_self (n2 D.sys.P (D.Gs s) ^ 2 - gco D.t s ^ 2)
  linarith

/-- the wave equation for a term -/
theorem Gs_wave (s : IV) : ∃ K, 0 ≤ K ∧ ∀ D : Dat.{u} M t₁, n2 D.sys.P (shellOp D.sys.P (‖toC s‖ ^ 2) (D.Gs s)) ^ 2 ≤ K * D.X := by
  have h1 : ∀ n, Fam.Sml (fun D : Dat.{u} M t₁ => √D.X) (Fam.dZ (Fam.dW (Pn M t₁ n s).1) - ((‖toC s‖ ^ 2 : ℝ) : ℂ) • (Pn M t₁ n s).1) := fun n => by
    rw [Pn, val_usum, Fam.wave_sum]
    refine Fam.Sml.sum _ _ fun d hd => ?_
    have := rigidity (M := M) (t₁ := t₁) d
    rw [(Finset.mem_filter.1 hd).2] at this
    rw [Fam.val_prod]; exact this
  obtain ⟨K3, h3⟩ := h1 3
  obtain ⟨K2, h2⟩ := h1 2
  refine ⟨(4 * |K3| + 3 * |K2|) ^ 2, by positivity, fun D => ?_⟩
  have g3 : n2 D.sys.P (shellOp D.sys.P (‖toC s‖ ^ 2) ((Pn M t₁ 3 s).1 D)) ≤ |K3| * √D.X := (h3 D).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  have g2 : n2 D.sys.P (shellOp D.sys.P (‖toC s‖ ^ 2) ((Pn M t₁ 2 s).1 D)) ≤ |K2| * √D.X := (h2 D).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  have e : shellOp D.sys.P (‖toC s‖ ^ 2) (D.Gs s) = ((4 * D.t ^ 3 : ℝ) : ℂ) • shellOp D.sys.P (‖toC s‖ ^ 2) ((Pn M t₁ 3 s).1 D)
      + ((-3 * D.t ^ 2 : ℝ) : ℂ) • shellOp D.sys.P (‖toC s‖ ^ 2) ((Pn M t₁ 2 s).1 D) := by
    rw [Gs]; simp only [shell_op, map_add, map_smul]
  have ht := D.t_pos'.le
  have ht1 := D.t_le
  have p2 : D.t ^ 2 ≤ 1 := pow_le_one₀ ht ht1
  have p3 : D.t ^ 3 ≤ 1 := pow_le_one₀ ht ht1
  have x0 := Real.sqrt_nonneg D.X
  have h5 : n2 D.sys.P (shellOp D.sys.P (‖toC s‖ ^ 2) (D.Gs s)) ≤ (4 * |K3| + 3 * |K2|) * √D.X := by
    rw [e]
    refine (Fam.n2_add _ _ _).trans ?_
    rw [n2_smul, n2_smul]
    have a1 : |4 * D.t ^ 3| ≤ 4 := by rw [abs_of_nonneg (by positivity)]; linarith
    have a2 : |-3 * D.t ^ 2| ≤ 3 := by rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]; linarith
    have b1 := mul_le_mul a1 g3 (n2_nonneg _ _) (by norm_num)
    have b2 := mul_le_mul a2 g2 (n2_nonneg _ _) (by norm_num)
    linarith
  have h6 := pow_le_pow_left₀ (n2_nonneg _ _) h5 2
  rwa [mul_pow, Real.sq_sqrt D.X_nonneg] at h6

/-- the terms are uniformly bounded -/
lemma Gs_bdd (s : IV) : ∃ B, 0 ≤ B ∧ ∀ D : Dat.{u} M t₁, n2 D.sys.P (D.Gs s) ≤ B := by
  obtain ⟨B3, h3⟩ := (((Pn M t₁ 3 s : Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys))).2 0).zero
  obtain ⟨B2, h2⟩ := (((Pn M t₁ 2 s : Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys))).2 0).zero
  have hb : ∀ (D : Dat.{u} M t₁) (f : smAlg D.sys.Ω) (B : ℝ), (∀ ω, ‖f.1 ω‖ ≤ B) → n2 D.sys.P f ≤ |B| := fun D f B hB => by
    have h5 := Fam.n2_mul_le D.sys.P f 1 fun ω => (hB ω).trans (le_abs_self B)
    have h6 : n2 D.sys.P (1 : smAlg D.sys.Ω) = 1 := by
      rw [n2]
      have : ∀ ω : D.sys.Ω, ‖(1 : smAlg D.sys.Ω).1 ω‖ ^ 2 = 1 := fun ω => by change ‖(1 : ℂ)‖ ^ 2 = 1; simp
      simp [this]
    rwa [mul_one, h6, mul_one] at h5
  refine ⟨4 * |B3| + 3 * |B2|, by positivity, fun D => ?_⟩
  have ht := D.t_pos'.le
  have ht1 := D.t_le
  have p2 : D.t ^ 2 ≤ 1 := pow_le_one₀ ht ht1
  have p3 : D.t ^ 3 ≤ 1 := pow_le_one₀ ht ht1
  rw [Gs]
  refine (Fam.n2_add _ _ _).trans ?_
  rw [n2_smul, n2_smul]
  have a1 : |4 * D.t ^ 3| ≤ 4 := by rw [abs_of_nonneg (by positivity)]; linarith
  have a2 : |-3 * D.t ^ 2| ≤ 3 := by rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]; linarith
  exact add_le_add (mul_le_mul a1 (hb D _ _ (h3 D)) (n2_nonneg _ _) (by norm_num)) (mul_le_mul a2 (hb D _ _ (h2 D)) (n2_nonneg _ _) (by norm_num))

/-- the frequencies that occur -/
noncomputable def TF : Finset IV := by
  classical exact Finset.univ.image (fun d : Fin 2 → Fin 24 => ∑ j, Dvec (d j)) ∪ Finset.univ.image fun d : Fin 3 → Fin 24 => ∑ j, Dvec (d j)
lemma TF_iff {s : IV} : s ∈ TF ↔ (∃ d : Fin 2 → Fin 24, ∑ j, Dvec (d j) = s) ∨ ∃ d : Fin 3 → Fin 24, ∑ j, Dvec (d j) = s := by
  simp [TF]
attribute [irreducible] TF
lemma val_prod' {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] {n : ℕ} (f : Fin n → smAlg Ω) (ω : Ω) : (∏ i, f i).1 ω = ∏ i, (f i).1 ω := by
  rw [show ((∏ i, f i : smAlg Ω)).1 = ∏ i, (f i).1 from map_prod (smAlg Ω).val f _, Finset.prod_apply]
lemma sum_Pn {n : ℕ} (h : ∀ d : Fin n → Fin 24, ∑ j, Dvec (d j) ∈ TF) (D : Dat.{u} M t₁) (ω : D.sys.Ω) : ∑ s ∈ TF, ((Pn M t₁ n s).1 D).1 ω = (∑ j, D.pt ω j) ^ n := by
  simp only [Pn_val, val_sum, val_prod']
  rw [Fintype.sum_pow]
  exact Finset.sum_fiberwise_of_maps_to (g := fun d : Fin n → Fin 24 => ∑ j, Dvec (d j)) (fun d _ => h d) fun d => ∏ j, D.pt ω (d j)
lemma us_val (D : Dat.{u} M t₁) (ω : D.sys.Ω) : D.us.1 ω = (D.t : ℂ) * ∑ j, D.pt ω j := by
  have h : D.us.1 ω = (D.t : ℂ) * (∑ j, V M t₁ j D).1 ω := rfl
  rw [h, val_sum]; rfl
lemma Gs_val (D : Dat.{u} M t₁) (s : IV) (ω : D.sys.Ω) :
    (D.Gs s).1 ω = ((4 * D.t ^ 3 : ℝ) : ℂ) * ((Pn M t₁ 3 s).1 D).1 ω + ((-3 * D.t ^ 2 : ℝ) : ℂ) * ((Pn M t₁ 2 s).1 D).1 ω := rfl
theorem sum_Gs (D : Dat.{u} M t₁) (ω : D.sys.Ω) : (∑ s ∈ TF, D.Gs s).1 ω = ((4 * D.ur ω ^ 3 - 3 * D.ur ω ^ 2 : ℝ) : ℂ) := by
  have h3 := sum_Pn (fun d : Fin 3 → Fin 24 => TF_iff.2 (Or.inr ⟨d, rfl⟩)) D ω
  have h2 := sum_Pn (fun d : Fin 2 → Fin 24 => TF_iff.2 (Or.inl ⟨d, rfl⟩)) D ω
  have h1 := (ur_eq D ω).symm.trans (us_val D ω)
  rw [val_sum]
  simp only [Gs_val]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, h2]
  push_cast
  rw [h1]; ring

lemma rp_zero {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (m : Cut0) : Rp m (0 : smAlg Ω) := fun ω => by
  change ∫ y, m.kr y * 0 = 0; simp
lemma rp_sum {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] {κ : Type*} {m : Cut0} (T : Finset κ) (f : κ → smAlg Ω) (h : ∀ i ∈ T, Rp m (f i)) : Rp m (∑ i ∈ T, f i) :=
  Finset.sum_induction f (Rp m) (fun _ _ => Rp.add) (rp_zero m) h
lemma prod_rp' {n : ℕ} (d : Fin (n + 1) → Fin 24) (D : Dat.{u} M t₁) : Rp (lev n (toC (∑ j, Dvec (d j)))) (∏ j, V M t₁ (d j) D) := by
  have := prod_rp d D
  rwa [Finset.prod_apply] at this
lemma Gs_con (D : Dat.{u} M t₁) (s : IV) : (R2 D.sys.P).Con (cl D.sys.P (D.Gs s)) {k | ‖k - toC s‖ < 34 / 1000} := by
  have h3 : Rp (lev 2 (toC s)) ((Pn M t₁ 3 s).1 D) := by
    rw [Pn_val]; exact rp_sum _ _ fun d hd => by have := prod_rp' d D; rwa [(Finset.mem_filter.1 hd).2] at this
  have h2 : Rp (lev 2 (toC s)) ((Pn M t₁ 2 s).1 D) := by
    rw [Pn_val]; exact rp_sum _ _ fun d hd => by have := prod_rp' d D; rw [(Finset.mem_filter.1 hd).2] at this; exact rp_lev_succ this
  exact (con_lev ((h3.smul _).add (h2.smul _))).mono fun k hk => by
    have h4 : ‖k - toC s‖ < 0.011 + 0.0115 * (2 : ℕ) := hk
    exact lt_of_lt_of_le h4 (show (0.011 + 0.0115 * (2 : ℕ) : ℝ) ≤ 34 / 1000 by norm_num)

lemma TF_rep {s : IV} (h : s ∈ TF) : ∃ n : ℕ, 2 ≤ n ∧ n ≤ 3 ∧ ∃ d : Fin n → Fin 24, ∑ j, Dvec (d j) = s := by
  rcases TF_iff.1 h with ⟨d, h⟩ | ⟨d, h⟩
  · exact ⟨2, le_rfl, by norm_num, d, h⟩
  · exact ⟨3, by norm_num, le_rfl, d, h⟩
lemma TF_sep {s s' : IV} (h : s ∈ TF) (h' : s' ∈ TF) (hne : s ≠ s') : 1 / 6 ≤ ‖toC s - toC s'‖ := by
  obtain ⟨n, n1, n2, d, rfl⟩ := TF_rep h
  obtain ⟨m, m1, m2, d', rfl⟩ := TF_rep h'
  exact sep_diff (by omega) (by omega) d d' hne
lemma Dc_le (i : Fin 24) : ‖Dc i‖ ≤ 2 := by
  have := q_bds
  rcases (Dc_mem_K i : ‖Dc i‖ = 1 ∨ ‖Dc i‖ = q) with h | h <;> rw [h] <;> linarith
lemma toC_sum_le {n : ℕ} (d : Fin n → Fin 24) : ‖toC (∑ j, Dvec (d j))‖ ≤ 2 * n := by
  induction n with
  | zero => simp [toC_zero]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, toC_add]
    refine (norm_add_le _ _).trans ?_
    push_cast; have := Dc_le (d (Fin.last n)); have h1 := ih fun j => d j.castSucc
    have h2 : ‖toC (Dvec (d (Fin.last n)))‖ ≤ 2 := this
    linarith
lemma TF_le {s : IV} (h : s ∈ TF) : ‖toC s‖ ≤ 6 := by
  obtain ⟨n, n1, n2, d, rfl⟩ := TF_rep h
  refine (toC_sum_le d).trans ?_
  have : (n : ℝ) ≤ 3 := by exact_mod_cast n2
  linarith
lemma mem_of_eq {α : Type*} {T : Finset α} {a b : α} (h : a ∈ T) (e : a = b) : b ∈ T := e ▸ h
lemma TF_TT {s : IV} (h : s ∈ TF) : s ∈ TT :=
  (TF_iff.1 h).elim (fun h => h.elim fun d e => mem_of_eq (cover2 d) e) fun h => h.elim fun d e => mem_of_eq (cover3 d) e
lemma TF_sub {s : IV} (h : s ∈ TF) : (∃ i, s = Dvec i) ∨ ∃ o, s = ofr o :=
  (Finset.mem_union.1 (TF_TT h)).elim (fun h1 => Or.inl ((Finset.mem_image.1 h1).elim fun i h2 => ⟨i, h2.2.symm⟩))
    fun h1 => Or.inr ((Finset.mem_image.1 h1).elim fun i h2 => ⟨i, h2.2.symm⟩)
end Dat
end Dodecagonal
