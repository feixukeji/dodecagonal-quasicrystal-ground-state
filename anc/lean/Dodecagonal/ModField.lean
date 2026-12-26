import Dodecagonal.ModCut
import Dodecagonal.PerGeom

/-! # Fields close to one star: the components, and Lemma 9.6 -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Rep OneStar
open scoped SchwartzMap InnerProductSpace ENNReal

/-- the wave vectors of the class `𝒲`: within `η₁ = 1/100` of the star `D`, or at distance at least `2η₁` from both circles -/
def WS : Set ℂ := {k | (∃ i, ‖k - Dc i‖ ≤ 1 / 100) ∨ (2 / 100 ≤ |‖k‖ - 1| ∧ 2 / 100 ≤ |‖k‖ - q|)}

/-- a field of the class `𝒲_M`, with a parameter `t ∈ [t₁, 5/141]` -/
structure Dat (M t₁ : ℝ) : Type (u + 1) where
  sys : Sys.{u}
  φ : sys.Ω → ℝ
  meas : Measurable φ
  bd : ∀ ω, |φ ω| ≤ M
  spec : ∀ᵐ k ∂(spm sys.P φ), k ∈ WS
  t : ℝ
  h0 : 4 / 141 < t₁
  ht : t₁ ≤ t
  ht' : t ≤ 5 / 141

lemma Fam.wave {ι : Type*} {s : ι → Sys.{u}} {x : ι → ℝ} {F : Fam.UR s} {c : ℂ} (h : Fam.qZ' (Fam.qW' (Fam.qk x F)) = algebraMap ℂ _ c * Fam.qk x F) :
    Fam.Sml x (Fam.dZ (Fam.dW F.1) - c • F.1) := by
  rw [Fam.qW_mk, Fam.qZ_mk, ← AlgHom.commutes (Fam.qk x), ← map_mul, Fam.qk_eq] at h
  have h3 := (h 0).zero
  have e : (algebraMap ℂ (Fam.UR s) c * F).1 = c • F.1 := by
    rw [← Algebra.smul_def]; rfl
  change Fam.Sml x (Fam.dZ (Fam.dW F.1) - (algebraMap ℂ (Fam.UR s) c * F).1) at h3
  rwa [e] at h3
lemma Fam.val_prod {ι : Type*} {s : ι → Sys.{u}} {n : ℕ} (F : Fin n → Fam.UR s) : (∏ j, F j).1 = ∏ j, (F j).1 :=
  map_prod (Fam.UA s).val F Finset.univ

namespace Dat
variable {M t₁ : ℝ}

lemma t_pos (D : Dat.{u} M t₁) : 4 / 141 < D.t := D.h0.trans_le D.ht
lemma t_pos' (D : Dat.{u} M t₁) : 0 < D.t := lt_trans (by norm_num) D.t_pos
lemma bmc (D : Dat.{u} M t₁) : Bm M fun ω => (D.φ ω : ℂ) := Dodecagonal.bmc D.meas D.bd

variable (M t₁) in
/-- the component of `φ` near `Dc j`, divided by `t`; this is `a_d(x) e^{i d·x}` in the notation of the paper -/
noncomputable def V (j : Fin 24) : Fam (Dat.sys : Dat.{u} M t₁ → Sys) := fun D => ((D.t⁻¹ : ℝ) : ℂ) • cvs (ct j).kr D.bmc

lemma V_rp (j : Fin 24) (D : Dat.{u} M t₁) : Rp (lev 0 (Dc j)) (V M t₁ j D) :=
  (cvs_rp _ _ (fun k hk => bcut_one ((bcut_ne hk).le.trans (by norm_num))) D.bmc).smul _

lemma V_bdd (j : Fin 24) : Fam.Bdd (V M t₁ j : Fam (Dat.sys : Dat.{u} M t₁ → Sys)) := by
  refine ⟨141 / 4 * |M * ∫ y, ‖(ct j).kr y‖|, fun D ω => ?_⟩
  have e : (V M t₁ j D).1 ω = ((D.t⁻¹ : ℝ) : ℂ) * cv (ct j).kr (fun ω => (D.φ ω : ℂ)) ω := rfl
  rw [e, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 D.t_pos')]
  refine mul_le_mul ?_ ((cv_norm_le _ D.bmc ω).trans (le_abs_self _)) (norm_nonneg _) (by norm_num)
  rw [show (141 / 4 : ℝ) = (4 / 141)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) D.t_pos.le

lemma cj_cvs {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] {φ : Ω → ℂ} {B : ℝ} {κ κ' : 𝓢(ℂ, ℂ)} (hκ : ∀ y, (starRingEnd ℂ) (κ y) = κ' y)
    (hB : Bm B φ) (hφ : ∀ ω, (starRingEnd ℂ) (φ ω) = φ ω) : cj (cvs κ hB) = cvs κ' hB := by
  refine Subtype.ext (funext fun ω => ?_)
  change (starRingEnd ℂ) (∫ y, κ y * φ (y +ᵥ ω)) = ∫ y, κ' y * φ (y +ᵥ ω)
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [map_mul, hκ, hφ])

lemma V_cj (j : Fin 24) (D : Dat.{u} M t₁) : cj (V M t₁ j D) = V M t₁ (negI j) D := by
  rw [V, V, cj_smul, conj_ofReal, cj_cvs (κ' := (ct (negI j)).kr) (fun y => ?_) _ fun ω => conj_ofReal _]
  rw [ct, bcut_kr_conj, ct, ← Dc_negI]

/-- the components at a point -/
noncomputable def pt (D : Dat.{u} M t₁) (ω : D.sys.Ω) (j : Fin 24) : ℂ := (V M t₁ j D).1 ω
lemma pt_neg (D : Dat.{u} M t₁) (ω : D.sys.Ω) (j : Fin 24) : D.pt ω (negI j) = (starRingEnd ℂ) (D.pt ω j) := by
  rw [pt, ← V_cj]; rfl

/-! ### Monomials -/

/-- the component with index `n < 24`, and `1` for `n = 24` -/
noncomputable def eS (M t₁ : ℝ) (n : ℕ) : Fam (Dat.sys : Dat.{u} M t₁ → Sys) := if h : n < 24 then V M t₁ ⟨n, h⟩ else 1
/-- its frequency -/
def frN (n : ℕ) : IV := if h : n < 24 then Dvec ⟨n, h⟩ else 0
/-- the monomials of degree at most two -/
noncomputable def mS (M t₁ : ℝ) (m : ℕ × ℕ) : Fam (Dat.sys : Dat.{u} M t₁ → Sys) := eS M t₁ m.1 * eS M t₁ m.2
def frM (m : ℕ × ℕ) : IV := frN m.1 + frN m.2

lemma eS_apply (n : ℕ) (D : Dat.{u} M t₁) (ω : D.sys.Ω) : (eS M t₁ n D).1 ω = OneStar.ext (D.pt ω) n := by
  unfold eS OneStar.ext
  split_ifs <;> rfl
lemma mS_apply (m : ℕ × ℕ) (D : Dat.{u} M t₁) (ω : D.sys.Ω) : (mS M t₁ m D).1 ω = mon (D.pt ω) m := by
  change (eS M t₁ m.1 D).1 ω * (eS M t₁ m.2 D).1 ω = _
  rw [eS_apply, eS_apply]; rfl
lemma eS_rp (n : ℕ) (D : Dat.{u} M t₁) : Rp (lev 0 (toC (frN n))) (eS M t₁ n D) := by
  unfold eS frN
  split_ifs with h
  · exact V_rp _ D
  · rw [toC_zero]; exact rp_lev_one 0
lemma mS_rp (m : ℕ × ℕ) (D : Dat.{u} M t₁) : Rp (lev 1 (toC (frM m))) (mS M t₁ m D) := by
  rw [frM, toC_add]; exact rp_lev_mul (eS_rp _ D) (eS_rp _ D)

/-- the components as elements of the algebra of uniformly smooth families -/
noncomputable def Vr (M t₁ : ℝ) (j : Fin 24) : Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys) := ⟨V M t₁ j, fun n => Fam.UA.of_rp n (V_rp j) (V_bdd j)⟩
noncomputable def eR (M t₁ : ℝ) (n : ℕ) : Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys) := if h : n < 24 then Vr M t₁ ⟨n, h⟩ else 1
noncomputable def mR (M t₁ : ℝ) (m : ℕ × ℕ) : Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys) := eR M t₁ m.1 * eR M t₁ m.2
lemma eR_val (n : ℕ) : (eR M t₁ n : Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys)).1 = eS M t₁ n := by
  unfold eR eS; split_ifs <;> rfl
lemma mR_val (m : ℕ × ℕ) : (mR M t₁ m : Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys)).1 = mS M t₁ m := by
  change (eR M t₁ m.1).1 * (eR M t₁ m.2).1 = _; rw [eR_val, eR_val]; rfl

lemma fr_diffs : ∀ d ∈ diffs5, frM d.1 = frM d.2 := by decide +kernel

lemma si_of (x : Dat.{u} M t₁ → ℝ) {F : Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys)} {m : Cut0} (h : ∀ D, Rp m (F.1 D)) (h' : Fam.Sml x F.1) : F ∈ Fam.SI _ x :=
  fun n => Fam.Cl.of_rp x n h h'

/-- if the differences in the certificate are small, the components satisfy the relations of a character -/
theorem chRel {x : Dat.{u} M t₁ → ℝ} (hx : ∀ d ∈ diffs5, Fam.Sml x (mS M t₁ d.1 - mS M t₁ d.2)) : ChRel fun j => Fam.qk x (Vr M t₁ j) := by
  have key : ∀ d ∈ diffs5, Fam.qk x (mR M t₁ d.1) = Fam.qk x (mR M t₁ d.2) := by
    intro d hd
    rw [Fam.qk_eq]
    refine si_of x (m := lev 1 (toC (frM d.1))) (fun D => ?_) ?_
    · change Rp _ ((mR M t₁ d.1).1 D - (mR M t₁ d.2).1 D)
      rw [mR_val, mR_val]
      exact (mS_rp d.1 D).sub (by rw [fr_diffs d hd]; exact mS_rp d.2 D)
    · change Fam.Sml x ((mR M t₁ d.1).1 - (mR M t₁ d.2).1)
      rw [mR_val, mR_val]; exact hx d hd
  have e1 : ∀ i : Fin 24, eR M t₁ i.1 = (Vr M t₁ i : Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys)) := fun i => by rw [eR, dif_pos i.2]
  have e2 : eR M t₁ 24 = (1 : Fam.UR (Dat.sys : Dat.{u} M t₁ → Sys)) := by rw [eR, dif_neg (by norm_num)]
  have k1 : ∀ (i j l : Fin 24), ((i.1, 24), (j.1, l.1)) ∈ diffs5 → Fam.qk x (Vr M t₁ i) = Fam.qk x (Vr M t₁ j) * Fam.qk x (Vr M t₁ l) := by
    intro i j l h
    have := key _ h
    rwa [mR, mR, e1, e1, e1, e2, mul_one, map_mul] at this
  have k2 : ∀ (i j : Fin 24), ((24, 24), (i.1, j.1)) ∈ diffs5 → Fam.qk x (Vr M t₁ i) * Fam.qk x (Vr M t₁ j) = 1 := by
    intro i j h
    have := key _ h
    rw [mR, mR, e1, e1, e2, mul_one, map_mul, map_one] at this
    exact this.symm
  have hn : ∀ i : Fin 24, ((24, 24), (i.1, (negI i).1)) ∈ diffs5 ∨ ((24, 24), ((negI i).1, i.1)) ∈ diffs5 := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := rel_mem5
  exact ⟨fun i => by
    rcases hn i with h | h
    · exact k2 _ _ h
    · rw [mul_comm]; exact k2 _ _ h, k1 4 2 6 h1, k1 5 3 7 h2, k1 12 0 1 h3, k1 13 1 2 h4, k1 14 2 3 h5, k1 15 3 4 h6, k1 16 4 5 h7, k1 17 5 6 h8⟩

/-! ### The two quantities -/

/-- `𝔼 |p(a)|²`: the sum over all pairs of monomials of degree at most two with equal frequency, including `1` and `|a_d|²` -/
noncomputable def EP (D : Dat.{u} M t₁) : ℝ :=
  ∑ m : Fin 25 × Fin 25, ∑ m' : Fin 25 × Fin 25, if frM (m.1, m.2) = frM (m'.1, m'.2) then
    ∫ ω, ‖mon (D.pt ω) (m.1, m.2) - mon (D.pt ω) (m'.1, m'.2)‖ ^ 2 ∂D.sys.P else 0
/-- the sum of the squares in the certificate for one star -/
noncomputable def ED (D : Dat.{u} M t₁) : ℝ := ∫ ω, diffSum (D.pt ω) diffs5 ∂D.sys.P
/-- the profile of the part `u` near the star -/
noncomputable def ctS (k : ℂ) : ℝ := ∑ j, ctr j k
/-- `𝔼 (Lu)²` -/
noncomputable def EL (D : Dat.{u} M t₁) : ℝ := ∫ k, ctS k ^ 2 * Wsym k ∂(spm D.sys.P D.φ)

lemma n2_sq {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) (f : smAlg Ω) : n2 P f ^ 2 = ∫ ω, ‖f.1 ω‖ ^ 2 ∂P :=
  Real.sq_sqrt (integral_nonneg fun _ => by positivity)
lemma n2_mS (m m' : ℕ × ℕ) (D : Dat.{u} M t₁) : n2 D.sys.P ((mS M t₁ m - mS M t₁ m') D) ^ 2 = ∫ ω, ‖mon (D.pt ω) m - mon (D.pt ω) m'‖ ^ 2 ∂D.sys.P := by
  rw [n2_sq]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [← mS_apply]; rfl

lemma diffs_lt : ∀ d ∈ diffs5, (d.1.1 < 25 ∧ d.1.2 < 25) ∧ (d.2.1 < 25 ∧ d.2.2 < 25) := diffs5_lt
lemma EP_nonneg (D : Dat.{u} M t₁) : 0 ≤ D.EP := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
  split_ifs
  · exact integral_nonneg fun _ => by positivity
  · exact le_rfl
lemma EL_nonneg (D : Dat.{u} M t₁) : 0 ≤ D.EL := integral_nonneg fun k => mul_nonneg (sq_nonneg _) (Wsym_nonneg k)
lemma le_EP {m m' : ℕ × ℕ} (h1 : m.1 < 25) (h2 : m.2 < 25) (h3 : m'.1 < 25) (h4 : m'.2 < 25) (h : frM m = frM m') (D : Dat.{u} M t₁) :
    n2 D.sys.P ((mS M t₁ m - mS M t₁ m') D) ^ 2 ≤ D.EP := by
  have h0 : ∀ m m' : Fin 25 × Fin 25, 0 ≤ if frM (m.1, m.2) = frM (m'.1, m'.2) then ∫ ω, ‖mon (D.pt ω) (m.1, m.2) - mon (D.pt ω) (m'.1, m'.2)‖ ^ 2 ∂D.sys.P else 0 := by
    intro m m'; split_ifs
    · exact integral_nonneg fun _ => by positivity
    · exact le_rfl
  refine le_trans ?_ (Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun m' _ => h0 m m') (Finset.mem_univ ((⟨m.1, h1⟩, ⟨m.2, h2⟩) : Fin 25 × Fin 25)))
  refine le_trans ?_ (Finset.single_le_sum (fun m' _ => h0 _ m') (Finset.mem_univ ((⟨m'.1, h3⟩, ⟨m'.2, h4⟩) : Fin 25 × Fin 25)))
  rw [if_pos h, n2_mS]

lemma mon_int (D : Dat.{u} M t₁) (m m' : ℕ × ℕ) : Integrable (fun ω => ‖mon (D.pt ω) m - mon (D.pt ω) m'‖ ^ 2) D.sys.P := by
  have h := (smAlg.memLp (P := D.sys.P) ((mS M t₁ m - mS M t₁ m') D) 2).integrable_norm_pow two_ne_zero
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [← mS_apply]; rfl
lemma le_ED {d : (ℕ × ℕ) × (ℕ × ℕ)} (h : d ∈ diffs5) (D : Dat.{u} M t₁) : n2 D.sys.P ((mS M t₁ d.1 - mS M t₁ d.2) D) ^ 2 ≤ D.ED := by
  rw [n2_mS, ED]
  have hi : ∀ l : List ((ℕ × ℕ) × (ℕ × ℕ)), Integrable (fun ω => diffSum (D.pt ω) l) D.sys.P := by
    intro l
    induction l with
    | nil => simp [diffSum]
    | cons e l ih => simp only [diffSum, List.map_cons, List.sum_cons] at ih ⊢; exact (D.mon_int _ _).add ih
  refine integral_mono (D.mon_int _ _) (hi _) fun ω => ?_
  apply List.single_le_sum
  · intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨d, _, rfl⟩ := hy
    positivity
  · exact List.mem_map.2 ⟨_, h, rfl⟩
lemma ED_nonneg (D : Dat.{u} M t₁) : 0 ≤ D.ED := integral_nonneg fun _ => diffSum_nonneg _ _

lemma sml_of_sq {x : Dat.{u} M t₁ → ℝ} {F : Fam (Dat.sys : Dat.{u} M t₁ → Sys)} (h0 : ∀ D, 0 ≤ x D) {K : ℝ} (hK : 0 ≤ K) (h : ∀ D, n2 D.sys.P (F D) ^ 2 ≤ K * x D) : Fam.Sml (fun D => √(x D)) F :=
  ⟨√K, fun D => by rw [← Real.sqrt_mul hK]; exact Real.le_sqrt_of_sq_le (h D)⟩
lemma sq_of_sml {x : Dat.{u} M t₁ → ℝ} {F : Fam (Dat.sys : Dat.{u} M t₁ → Sys)} (h0 : ∀ D, 0 ≤ x D) (h : Fam.Sml (fun D => √(x D)) F) : ∃ K, 0 ≤ K ∧ ∀ D, n2 D.sys.P (F D) ^ 2 ≤ K * x D := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K ^ 2, by positivity, fun D => ?_⟩
  have := pow_le_pow_left₀ (n2_nonneg _ _) (hK D) 2
  rwa [mul_pow, Real.sq_sqrt (h0 D)] at this

lemma mR_ch {x : Dat.{u} M t₁ → ℝ} (h : ChRel fun j => Fam.qk x (Vr M t₁ j)) (m : ℕ × ℕ) : Fam.qk x (mR M t₁ m) = (h.ch (frM m) : Fam.QR _ x) := by
  have h1 : ∀ n, Fam.qk x (eR M t₁ n) = (h.ch (frN n) : Fam.QR _ x) := by
    intro n
    unfold eR frN
    split_ifs with hn
    · rw [h.ch_D]; rfl
    · rw [h.ch_zero, map_one]; rfl
  rw [mR, map_mul, h1, h1, frM, h.ch_add]; rfl

/-- all differences of monomials of equal frequency are controlled by those of the certificate -/
theorem EP_le : ∃ K, 0 ≤ K ∧ ∀ D : Dat.{u} M t₁, D.EP ≤ K * D.ED := by
  have h := chRel (M := M) (t₁ := t₁) (x := fun D => √(D.ED)) fun d hd => sml_of_sq ED_nonneg zero_le_one fun D => by rw [one_mul]; exact le_ED hd D
  have h1 : ∀ m m' : Fin 25 × Fin 25, ∃ K, 0 ≤ K ∧ ∀ D : Dat.{u} M t₁, (if frM (m.1, m.2) = frM (m'.1, m'.2) then
      ∫ ω, ‖mon (D.pt ω) (m.1, m.2) - mon (D.pt ω) (m'.1, m'.2)‖ ^ 2 ∂D.sys.P else 0) ≤ K * D.ED := by
    intro m m'
    split_ifs with hf
    · have h2 : Fam.qk (fun D => √(D.ED)) (mR M t₁ (m.1, m.2)) = Fam.qk (fun D => √(D.ED)) (mR M t₁ (m'.1, m'.2)) := by rw [mR_ch h, mR_ch h, hf]
      have h3 := (Fam.qk_eq.1 h2 0).zero
      change Fam.Sml _ ((mR M t₁ _).1 - (mR M t₁ _).1) at h3
      rw [mR_val, mR_val] at h3
      obtain ⟨K, h4, h5⟩ := sq_of_sml ED_nonneg h3
      exact ⟨K, h4, fun D => by rw [← n2_mS]; exact h5 D⟩
    · exact ⟨0, le_rfl, fun D => by rw [zero_mul]⟩
  choose K hK h2 using h1
  refine ⟨∑ m, ∑ m', K m m', Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hK _ _, fun D => ?_⟩
  rw [EP, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m' _ => h2 m m' D

/-! ### The wave equations -/

/-- the class of the field in `L²` -/
noncomputable def gc (D : Dat.{u} M t₁) : Lp ℂ 2 D.sys.P := Dodecagonal.gc D.sys.P D.meas D.bd

lemma ctr_le_ctS (j : Fin 24) (k : ℂ) : ctr j k ≤ ctS k := Finset.single_le_sum (f := fun j => ctr j k) (fun _ _ => bpr_nonneg) (Finset.mem_univ j)
lemma ctS_nonneg (k : ℂ) : 0 ≤ ctS k := Finset.sum_nonneg fun _ _ => bpr_nonneg
lemma ctS_meas : Measurable ctS := Finset.measurable_fun_sum _ fun _ _ => bpr_meas

lemma ctr_W (j : Fin 24) (k : ℂ) : ctr j k ^ 2 * (‖k‖ ^ 2 - ‖Dc j‖ ^ 2) ^ 2 ≤ ctS k ^ 2 * Wsym k := by
  by_cases h : ctr j k = 0
  · rw [h]; have := mul_nonneg (sq_nonneg (ctS k)) (Wsym_nonneg k); linarith
  refine mul_le_mul (pow_le_pow_left₀ bpr_nonneg (ctr_le_ctS j k) 2) ?_ (sq_nonneg _) (sq_nonneg _)
  have h1 := bpr_ne h
  have h2 : |‖k‖ - ‖Dc j‖| < 0.0105 := (abs_norm_sub_norm_le _ _).trans_lt h1
  obtain ⟨h3, h4⟩ := abs_lt.1 h2
  have h5 := q_bds
  have h6 := q_sq
  have h7 := norm_nonneg k
  rw [Wsym, ← h6]
  rcases (Dc_mem_K j : ‖Dc j‖ = 1 ∨ ‖Dc j‖ = q) with h8 | h8 <;> rw [h8] at h3 h4 ⊢
  · have : 1 ≤ (q ^ 2 - ‖k‖ ^ 2) ^ 2 := by
      have : 1 ≤ q ^ 2 - ‖k‖ ^ 2 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg (1 - ‖k‖ ^ 2)]
  · have : 1 ≤ (1 - ‖k‖ ^ 2) ^ 2 := by
      have : 1 ≤ ‖k‖ ^ 2 - 1 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg (q ^ 2 - ‖k‖ ^ 2)]

lemma cl_V (j : Fin 24) (D : Dat.{u} M t₁) : cl D.sys.P (V M t₁ j D) = ((D.t⁻¹ : ℝ) : ℂ) • (R2 D.sys.P).rs D.gc (ctr j) := by
  rw [V, map_smul, cl_cut (ct j) D.bmc (gc_ae D.meas D.bd)]; rfl

lemma ctS_supp {k : ℂ} (h : ctS k ≠ 0) : ‖k‖ ≤ 2 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := bpr_ne hj
  have h2 : ‖k‖ ≤ ‖k - Dc j‖ + ‖Dc j‖ := by
    have := norm_add_le (k - Dc j) (Dc j)
    rwa [sub_add_cancel] at this
  have h5 := q_bds
  rcases (Dc_mem_K j : ‖Dc j‖ = 1 ∨ ‖Dc j‖ = q) with h8 | h8 <;> rw [h8] at h2 <;> linarith
lemma ctS_le (k : ℂ) : ctS k ≤ 24 := by
  refine (Finset.sum_le_sum fun j _ => (bpr_le : ctr j k ≤ 1)).trans ?_
  simp
lemma ctW_bmr : Bmr fun k => ctS k ^ 2 * Wsym k := by
  refine ⟨(ctS_meas.pow_const 2).mul Wsym_continuous.measurable, 24 ^ 2 * 625, fun k => ?_⟩
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Wsym_nonneg k))]
  by_cases h : ctS k = 0
  · rw [h]; norm_num
  have h1 := ctS_supp h
  have h2 := norm_nonneg k
  refine mul_le_mul (pow_le_pow_left₀ (ctS_nonneg k) (ctS_le k) 2) ?_ (Wsym_nonneg k) (by norm_num)
  have h5 := q_bds
  have h3 : ‖k‖ ^ 2 ≤ 4 := by nlinarith
  have h4 : (1 - ‖k‖ ^ 2) ^ 2 ≤ 9 := by nlinarith [sq_nonneg ‖k‖]
  have h6 : (Q - ‖k‖ ^ 2) ^ 2 ≤ 4 ^ 2 := by
    rw [← q_sq]; exact sq_le_sq' (by nlinarith) (by nlinarith [sq_nonneg ‖k‖])
  rw [Wsym]
  nlinarith [sq_nonneg (1 - ‖k‖ ^ 2), sq_nonneg (Q - ‖k‖ ^ 2)]

theorem lap_small (j : Fin 24) : Fam.Sml (fun D : Dat.{u} M t₁ => √(D.EP + D.EL)) (Fam.dZ (Fam.dW (V M t₁ j)) - ((‖Dc j‖ ^ 2 : ℝ) : ℂ) • V M t₁ j) := by
  refine sml_of_sq (fun D => add_nonneg D.EP_nonneg D.EL_nonneg) (K := (141 / 4) ^ 2) (by norm_num) fun D => ?_
  have e : (Fam.dZ (Fam.dW (V M t₁ j)) - ((‖Dc j‖ ^ 2 : ℝ) : ℂ) • V M t₁ j) D = shellOp D.sys.P (‖Dc j‖ ^ 2) (V M t₁ j D) := rfl
  have h1 : cl D.sys.P (cvs (ct j).kr D.bmc) = (R2 D.sys.P).sp D.gc (ct j).f := cl_cut (ct j) D.bmc (gc_ae D.meas D.bd)
  have h2 := (nsq_op ((ct j).bmu.memLp _) h1 (Polynomial.X - Polynomial.C (‖Dc j‖ ^ 2))).2
  have e2 : shellOp D.sys.P (‖Dc j‖ ^ 2) (V M t₁ j D) = ((D.t⁻¹ : ℝ) : ℂ) • (fieldTr D.sys.P).op (Polynomial.X - Polynomial.C (‖Dc j‖ ^ 2)) (cvs (ct j).kr D.bmc) := by
    rw [shell_op, V, map_smul]
  rw [e, e2, n2_cl, map_smul, norm_smul, mul_pow, h2, norm_real, Real.norm_eq_abs, sq_abs]
  have h3 : (D.t⁻¹) ^ 2 ≤ (141 / 4) ^ 2 := by
    refine pow_le_pow_left₀ (inv_pos.2 D.t_pos').le ?_ 2
    rw [show (141 / 4 : ℝ) = (4 / 141)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) D.t_pos.le
  refine mul_le_mul h3 ?_ (integral_nonneg fun _ => by positivity) (by norm_num)
  refine le_trans ?_ (le_add_of_nonneg_left D.EP_nonneg)
  rw [EL, gc, gc_spec]
  have h4 : ∀ k, ‖(ct j).f k‖ ^ 2 * (Polynomial.eval (‖k‖ ^ 2) (Polynomial.X - Polynomial.C (‖Dc j‖ ^ 2))) ^ 2 = ctr j k ^ 2 * (‖k‖ ^ 2 - ‖Dc j‖ ^ 2) ^ 2 := by
    intro k
    rw [show (ct j).f k = (ctr j k : ℂ) from rfl, norm_real, Real.norm_eq_abs, sq_abs]; simp
  simp only [h4]
  have h5 := (nsq_op ((ct j).bmu.memLp _) h1 (Polynomial.X - Polynomial.C (‖Dc j‖ ^ 2))).1
  rw [gc, gc_spec] at h5
  simp only [h4] at h5
  exact integral_mono h5 (bmr_int ctW_bmr _) (ctr_W j)

/-- `X = 𝔼|p(a)|² + 𝔼(Lu)²` -/
noncomputable def X (D : Dat.{u} M t₁) : ℝ := D.EP + D.EL
lemma X_nonneg (D : Dat.{u} M t₁) : 0 ≤ D.X := add_nonneg D.EP_nonneg D.EL_nonneg

theorem chRelX : ChRel fun j => Fam.qk (fun D : Dat.{u} M t₁ => √D.X) (Vr M t₁ j) := chRel fun d hd => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := diffs_lt d hd
  exact sml_of_sq X_nonneg zero_le_one fun D => by
    rw [one_mul]; exact (le_EP h1 h2 h3 h4 (fr_diffs d hd) D).trans (le_add_of_nonneg_right D.EL_nonneg)

theorem chLapX : ChLap (R := Fam.QR (Dat.sys : Dat.{u} M t₁ → Sys) fun D => √D.X) Fam.qZ' Fam.qW' fun j => Fam.qk (fun D : Dat.{u} M t₁ => √D.X) (Vr M t₁ j) :=
  Fam.chLap fun j => si_of _ (m := lev 0 (Dc j)) (fun D => (((V_rp j D).derL _ _).derL _ _).sub ((V_rp j D).smul _)) (lap_small j)

/-- **Lemma 9.6** for products of any number of components: `(-Δ - |s|²) χ` is small in mean square -/
theorem rigidity {n : ℕ} (d : Fin n → Fin 24) : Fam.Sml (fun D : Dat.{u} M t₁ => √D.X)
    (Fam.dZ (Fam.dW (∏ j, V M t₁ (d j))) - ((‖toC (∑ j, Dvec (d j))‖ ^ 2 : ℝ) : ℂ) • ∏ j, V M t₁ (d j)) := by
  have h1 := chLapX.main (chRelX (M := M) (t₁ := t₁)) (∑ j, Dvec (d j))
  have h2 : ((chRelX (M := M) (t₁ := t₁)).ch (∑ j, Dvec (d j))).val = Fam.qk (fun D : Dat.{u} M t₁ => √D.X) (∏ j, Vr M t₁ (d j)) := by
    rw [map_prod]; exact (chRelX.prod_eq d).symm
  rw [h2] at h1
  have h3 := Fam.wave h1
  rwa [Fam.val_prod] at h3
end Dat
end Dodecagonal
