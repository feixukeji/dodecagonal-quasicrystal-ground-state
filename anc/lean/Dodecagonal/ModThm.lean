import Dodecagonal.ModLower
import Dodecagonal.Upper

/-! # Theorem 9.5: fields close to one star, and Lemma 9.6 -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Rep OneStar Set Flow
open scoped SchwartzMap InnerProductSpace ENNReal

/-! ### The class `𝒲_M` and the two quantities -/

/-- the class `𝒲_M`: fields with `|φ| ≤ M` whose spectrum lies in
`⋃_{d ∈ D} B(d, η₁) ∪ {| |k| - 1 | ≥ 2η₁, | |k| - q | ≥ 2η₁}`, `η₁ = 1/100` -/
structure InW {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) (M : ℝ) (φ : Ω → ℝ) : Prop where
  meas : Measurable φ
  bd : ∀ ω, |φ ω| ≤ M
  spec : ∀ᵐ k ∂(spm P φ), k ∈ WS

/-- the component `a_d(x) e^{i d·x}`, `d = Dc j`, of the part `u = t ∑_d a_d e^{i d·x}` of `φ` near the star; here `x` is the position of `ω` in its orbit -/
noncomputable def compo {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] (t : ℝ) (φ : Ω → ℝ) (ω : Ω) (j : Fin 24) : ℂ :=
  ((t⁻¹ : ℝ) : ℂ) * ∫ y, (ct j).kr y * (φ (y +ᵥ ω) : ℂ)

/-- `𝔼|p(a)|²`: the sum of the mean squares of all differences of two monomials of degree at most two in the `a_d`
with equal frequencies (index `24` stands for the constant `1`) -/
noncomputable def relDefect {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] (P : Measure Ω) (t : ℝ) (φ : Ω → ℝ) : ℝ :=
  ∑ m : Fin 25 × Fin 25, ∑ m' : Fin 25 × Fin 25, if Dat.frM (m.1, m.2) = Dat.frM (m'.1, m'.2) then
    ∫ ω, ‖mon (compo t φ ω) (m.1, m.2) - mon (compo t φ ω) (m'.1, m'.2)‖ ^ 2 ∂P else 0

/-- `𝔼(Lu)²` for the part `u` of the field near the star -/
noncomputable def nearElast {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] (P : Measure Ω) (φ : Ω → ℝ) : ℝ := ∫ k, Dat.ctS k ^ 2 * Wsym k ∂(spm P φ)

/-- the infimum of the energy over the class `𝒲_M` -/
noncomputable def infW (M r C : ℝ) : EReal := ⨅ (S : Sys.{0}) (φ : S.Ω → ℝ) (_ : InW S.P M φ), energyC S.P r C φ

/-- the data of a field of the class -/
def InW.dat {Ω : Type u} [i1 : MeasurableSpace Ω] [i2 : AddAction ℂ Ω] [i3 : MeasurableVAdd₂ ℂ Ω] {P : Measure Ω} [i4 : IsProbabilityMeasure P] [i5 : VAddInvariantMeasure ℂ Ω P]
    {M : ℝ} {φ : Ω → ℝ} (h : InW P M φ) {t₁ t : ℝ} (h0 : 4 / 141 < t₁) (ht : t₁ ≤ t) (ht' : t ≤ 5 / 141) : Dat.{u} M t₁ where
  sys := ⟨Ω, P⟩
  φ := φ
  meas := h.meas
  bd := h.bd
  spec := h.spec
  t := t
  h0 := h0
  ht := ht
  ht' := ht'

/-! ### Lemma 9.6 -/

/-- **Lemma 9.6.** For every monomial `χ = a_{d₁}⋯a_{d_n}` with total frequency `s = d₁ + ⋯ + d_n`, `𝔼|N_s χ|² ≤ K X`, `X = 𝔼|p(a)|² + 𝔼(Lu)²`.
Here `N_s χ · e^{i s·x} = (-Δ - |s|²)(χ e^{i s·x})`, which is `shellOp` applied to the product of the components. -/
theorem lemma_9_6 (M : ℝ) {t₁ : ℝ} (h0 : 4 / 141 < t₁) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ), InW P M φ → ∀ t : ℝ, t₁ ≤ t → t ≤ 5 / 141 →
      ∀ n : ℕ, n ≤ 3 → ∀ d : Fin n → Fin 24, ∃ χ : smAlg Ω, (∀ ω, χ.1 ω = ∏ j, compo t φ ω (d j)) ∧
        ∫ ω, ‖(shellOp P (‖∑ j, Dc (d j)‖ ^ 2) χ).1 ω‖ ^ 2 ∂P ≤ K * (relDefect P t φ + nearElast P φ) := by
  have h1 : ∀ p : (Σ n : Fin 4, Fin n → Fin 24), ∃ K, 0 ≤ K ∧ ∀ D : Dat.{u} M t₁,
      n2 D.sys.P ((Fam.dZ (Fam.dW (∏ j, Dat.V M t₁ (p.2 j))) - ((‖toC (∑ j, Dvec (p.2 j))‖ ^ 2 : ℝ) : ℂ) • ∏ j, Dat.V M t₁ (p.2 j)) D) ^ 2 ≤ K * D.X :=
    fun p => Dat.sq_of_sml Dat.X_nonneg (Dat.rigidity p.2)
  choose K hK hb using h1
  refine ⟨∑ p, K p, Finset.sum_nonneg fun p _ => hK p, fun Ω _ _ _ P _ _ φ hφ t ht ht' n hn d => ?_⟩
  set D := hφ.dat h0 ht ht'
  refine ⟨(∏ j, Dat.V M t₁ (d j)) D, fun ω => ?_, ?_⟩
  · have e : ((∏ j, Dat.V M t₁ (d j)) D).1 ω = ∏ j, D.pt ω (d j) := by
      rw [Finset.prod_apply]; exact Dat.val_prod' (fun j => Dat.V M t₁ (d j) D) ω
    exact e
  · have h2 := hb ⟨⟨n, by omega⟩, d⟩ D
    rw [Dat.n2_sq] at h2
    have e : toC (∑ j, Dvec (d j)) = ∑ j, Dc (d j) := by
      have : ∀ m : ℕ, ∀ d : Fin m → Fin 24, toC (∑ j, Dvec (d j)) = ∑ j, Dc (d j) := by
        intro m
        induction m with
        | zero => intro d; simp [toC_zero]
        | succ m ih => intro d; rw [Fin.sum_univ_castSucc, toC_add, ih, Fin.sum_univ_castSucc]; rfl
      exact this n d
    rw [← e]
    refine (le_of_eq ?_).trans (h2.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun p _ => hK p) (Finset.mem_univ _)) D.X_nonneg))
    rfl

/-! ### The trial field -/

/-- the frequencies of the trial field are at distance at least `0.03` from both circles -/
def offChk (v : IV) : Bool :=
  let lo : ℚ := formA v + (if 0 ≤ formB v then 17320508 / 10000000 else 17320509 / 10000000) * formB v
  let hi : ℚ := formA v + (if 0 ≤ formB v then 17320509 / 10000000 else 17320508 / 10000000) * formB v
  (decide (hi ≤ 94 / 100) || decide (1061 / 1000 ≤ lo)) && (decide (hi ≤ 3616 / 1000) || decide (385 / 100 ≤ lo))
lemma off_rp : ∀ i, offChk (rp i) = true := by decide +kernel
lemma off_zero : offChk 0 = true := by decide +kernel
lemma off_spec {v : IV} (h : offChk v = true) : 3 / 100 ≤ |‖toC v‖ - 1| ∧ 3 / 100 ≤ |‖toC v‖ - q| := by
  simp only [offChk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have h0 := norm_nonneg (toC v)
  have e := norm_sq_toC v
  have q1 : 1.9318 < q ∧ q < 1.9319 := by
    have h1 := q_sq
    have h2 := q_bds.1
    have h3 : Q = 2 + √3 := rfl
    have h4 := sqrt3_gt
    have h5 := sqrt3_lt
    constructor <;> nlinarith
  have b : (((formA v + (if 0 ≤ formB v then 17320508 / 10000000 else 17320509 / 10000000) * formB v : ℚ)) : ℝ) ≤ ‖toC v‖ ^ 2 ∧
      ‖toC v‖ ^ 2 ≤ (((formA v + (if 0 ≤ formB v then 17320509 / 10000000 else 17320508 / 10000000) * formB v : ℚ)) : ℝ) := by
    rw [e]
    have h4 := sqrt3_gt
    have h5 := sqrt3_lt
    split_ifs with hb
    · have : (0 : ℝ) ≤ formB v := by exact_mod_cast hb
      push_cast; constructor <;> nlinarith
    · have : (formB v : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hb).le
      push_cast; constructor <;> nlinarith
  have hlo : ∀ {c : ℚ} {x : ℚ}, c ≤ x → (x : ℝ) ≤ ‖toC v‖ ^ 2 → (c : ℝ) ≤ ‖toC v‖ ^ 2 := fun h h' => le_trans (by exact_mod_cast h) h'
  have hhi : ∀ {c : ℚ} {x : ℚ}, x ≤ c → ‖toC v‖ ^ 2 ≤ (x : ℝ) → ‖toC v‖ ^ 2 ≤ (c : ℝ) := fun h h' => le_trans h' (by exact_mod_cast h)
  constructor
  · rcases h.1 with h1 | h1
    · have := hhi h1 b.2; push_cast at this
      rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); nlinarith
    · have := hlo h1 b.1; push_cast at this
      refine le_trans ?_ (le_abs_self _); nlinarith
  · rcases h.2 with h1 | h1
    · have := hhi h1 b.2; push_cast at this
      rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); nlinarith
    · have := hlo h1 b.1; push_cast at this
      refine le_trans ?_ (le_abs_self _); nlinarith
/-- a sum of two or three elements of `D` that is not in `D` is at distance at least `0.03` from both circles -/
theorem off_ofr (o : Option (Fin 50 × Fin 12)) : 3 / 100 ≤ |‖toC (ofr o)‖ - 1| ∧ 3 / 100 ≤ |‖toC (ofr o)‖ - q| := by
  rcases o with _ | p
  · exact off_spec off_zero
  · have h : ‖toC (ofr (some p))‖ = ‖toC (rp p.1)‖ := by
      change ‖toC (mulζ^[p.2.1] (rp p.1))‖ = _
      exact iter_inv (F := fun s => ‖toC s‖) (fun s => by simp only [toC_mulζ, norm_mul, norm_ζ, one_mul]) _ _
    rw [h]; exact off_spec (off_rp _)

lemma WS_meas : MeasurableSet WS := by
  have e : WS = (⋃ i, Metric.closedBall (Dc i) (1 / 100)) ∪ QQ := by
    ext k; simp only [WS, QQ, mem_setOf_eq, mem_union, mem_iUnion, Metric.mem_closedBall, dist_eq_norm]
  rw [e]; exact (MeasurableSet.iUnion fun i => measurableSet_closedBall).union QQ_meas
lemma triF_InW {t a M : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 5 / 141) (ha : 0 ≤ a) (hM : 1 ≤ M) (haM : a * Bw ≤ 1 / 10) : InW (haar (gens 1)) M (triF t a) where
  meas := (triT t a).f_continuous (gens 1) |>.measurable
  bd l := (triF_le h0 (h1.trans (by norm_num)) ha l).trans (by linarith)
  spec := by
    rw [triF, ((triT t a).isSpectral (gens 1)).spm_eq, Trig.specM, ae_finsetSum_measure_iff]
    rintro (i | o) -
    · refine Measure.ae_smul_measure ((ae_dirac_iff WS_meas).2 ?_) _
      · refine Or.inl ⟨i, ?_⟩
        change ‖kv (gens 1) (vecZ (Dvec i)) - Dc i‖ ≤ _
        rw [kv_vecZ, one_mul, Dc, sub_self, norm_zero]; norm_num
    · refine Measure.ae_smul_measure ((ae_dirac_iff WS_meas).2 ?_) _
      · change kv (gens 1) (vecZ (ofr o)) ∈ WS
        rw [kv_vecZ, one_mul]
        have := off_ofr o
        exact Or.inr ⟨by linarith [this.1], by linarith [this.2]⟩

/-! ### Theorem 9.5 -/

/-- the lower bound for all fields of the class, on any probability space, with the control of `𝔼|p(a)|²` and `𝔼(Lu)²` -/
theorem theorem_9_5_lower (M : ℝ) {t₁ : ℝ} (h0 : 4 / 141 < t₁) : ∃ c K C₀ : ℝ, 0 < c ∧ 0 ≤ K ∧ 1 ≤ C₀ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ), InW P M φ → ∀ t : ℝ, t₁ ≤ t → t ≤ 5 / 141 → ∀ C : ℝ, C₀ ≤ C →
      ((eOf t - e1 t / C + c * (relDefect P t φ + nearElast P φ) + C / 2 * nearElast P φ - K / C ^ 2 : ℝ) : EReal) ≤ energyC P (rOf t) C φ := by
  obtain ⟨c, K, C₀, hc, hK, hC₀, h⟩ := Dat.lower.{u} (M := M) h0
  refine ⟨c, K, C₀, hc, hK, by linarith, fun Ω _ _ _ P _ _ φ hφ t ht ht' C hC => ?_⟩
  have hC0 : 0 < C := by linarith
  by_cases hE : elast P φ = ∞
  · rw [energyC, hE, ENNReal.mul_top (by simpa using hC0)]
    exact le_top.trans (le_of_eq (by rfl))
  · have h1 := h (hφ.dat h0 ht ht') hE C hC
    have e : energyC P (rOf t) C φ = ((C * (elast P φ).toReal + energyF P (rOf t) φ : ℝ) : EReal) := by
      have k : C * (elast P φ).toReal = (ENNReal.ofReal C * elast P φ).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0.le]
      rw [energyC, EReal.coe_add, k, EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE)]
    rw [e]
    exact EReal.coe_le_coe_iff.2 h1

lemma relDefect_nonneg {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] (P : Measure Ω) (t : ℝ) (φ : Ω → ℝ) : 0 ≤ relDefect P t φ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
  split_ifs
  · exact integral_nonneg fun _ => by positivity
  · exact le_rfl
lemma nearElast_nonneg {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] (P : Measure Ω) (φ : Ω → ℝ) : 0 ≤ nearElast P φ := integral_nonneg fun k => mul_nonneg (sq_nonneg _) (Wsym_nonneg k)

/-- the trial field -/
theorem theorem_9_5_upper {M : ℝ} (hM : 1 ≤ M) : ∃ K C₀ : ℝ, 0 ≤ K ∧ 1 ≤ C₀ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 5 / 141 → ∀ C : ℝ, C₀ ≤ C → infW M (rOf t) C ≤ ((eOf t - e1 t / C + K / C ^ 2 : ℝ) : EReal) := by
  refine ⟨Kup, max 1 (10 * Bw), Kup_nonneg, le_max_left _ _, fun t h0 h1 C hC => ?_⟩
  have hC1 : 1 ≤ C := (le_max_left _ _).trans hC
  have hC2 : 10 * Bw ≤ C := (le_max_right _ _).trans hC
  have hW : InW (haar (gens 1)) M (triF t (1 / C)) := triF_InW h0 h1 (by positivity) hM (by rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  exact (iInf₂_le_of_le (⟨Flow (gens 1), haar (gens 1)⟩ : Sys.{0}) (triF t (1 / C)) (iInf_le _ hW)).trans (triF_energy h0 (h1.trans (by norm_num)) hC1)

/-- **Theorem 9.5, first part**, in the parameter `t ∈ [t₁, 5/141]`, `t₁ > 4/141`: `inf_{𝒲_M} E_{r,C} = e(r) - e₁(t)/C + O(C⁻²)` -/
theorem theorem_9_5_t {M : ℝ} (hM : 1 ≤ M) {t₁ : ℝ} (h0 : 4 / 141 < t₁) : ∃ K C₀ : ℝ, 0 ≤ K ∧ 1 ≤ C₀ ∧ ∀ t : ℝ, t₁ ≤ t → t ≤ 5 / 141 → ∀ C : ℝ, C₀ ≤ C →
    ((eOf t - e1 t / C - K / C ^ 2 : ℝ) : EReal) ≤ infW M (rOf t) C ∧ infW M (rOf t) C ≤ ((eOf t - e1 t / C + K / C ^ 2 : ℝ) : EReal) := by
  obtain ⟨c, K, C₀, hc, hK, hC₀, h⟩ := theorem_9_5_lower.{0} M h0
  obtain ⟨K', C₁, hK', hC₁, h'⟩ := theorem_9_5_upper hM
  refine ⟨K + K', max C₀ C₁, by positivity, hC₀.trans (le_max_left _ _), fun t ht ht' C hC => ?_⟩
  have hCa : C₀ ≤ C := (le_max_left _ _).trans hC
  have hCb : C₁ ≤ C := (le_max_right _ _).trans hC
  have hC0 : 0 < C := by linarith
  have e : (K + K') / C ^ 2 = K / C ^ 2 + K' / C ^ 2 := add_div _ _ _
  have e1 : 0 ≤ K / C ^ 2 := by positivity
  have e2 : 0 ≤ K' / C ^ 2 := by positivity
  constructor
  · refine le_iInf fun S => le_iInf fun φ => le_iInf fun hφ => le_trans (EReal.coe_le_coe_iff.2 ?_) (h S.Ω S.P φ hφ t ht ht' C hCa)
    have n1 := relDefect_nonneg S.P t φ
    have n2 := nearElast_nonneg S.P φ
    have n3 : 0 ≤ c * (relDefect S.P t φ + nearElast S.P φ) := by positivity
    have n4 : 0 ≤ C / 2 * nearElast S.P φ := by positivity
    rw [e]; linarith
  · refine (h' t (by linarith) ht' C hCb).trans (EReal.coe_le_coe_iff.2 ?_)
    rw [e]; linarith

/-- **Theorem 9.5, second part**, in the parameter `t`: near minimizers satisfy `𝔼|p(a)|² ≤ K/C²` and `𝔼(Lu)² ≤ K/C³` -/
theorem theorem_9_5_near_t {M : ℝ} (hM : 1 ≤ M) {t₁ : ℝ} (h0 : 4 / 141 < t₁) (K' : ℝ) : ∃ K C₀ : ℝ, 0 ≤ K ∧ 1 ≤ C₀ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ), InW P M φ → ∀ t : ℝ, t₁ ≤ t → t ≤ 5 / 141 → ∀ C : ℝ, C₀ ≤ C →
      energyC P (rOf t) C φ ≤ infW M (rOf t) C + ((K' / C ^ 2 : ℝ) : EReal) → relDefect P t φ ≤ K / C ^ 2 ∧ nearElast P φ ≤ K / C ^ 3 := by
  obtain ⟨c, K, C₀, hc, hK, hC₀, h⟩ := theorem_9_5_lower.{u} M h0
  obtain ⟨K₁, C₁, hK₁, hC₁, h'⟩ := theorem_9_5_upper hM
  set S := K + K₁ + |K'|
  have hS : 0 ≤ S := by positivity
  refine ⟨S / c + 2 * S, max C₀ C₁, by positivity, hC₀.trans (le_max_left _ _), fun Ω _ _ _ P _ _ φ hφ t ht ht' C hC he => ?_⟩
  have hCa : C₀ ≤ C := (le_max_left _ _).trans hC
  have hCb : C₁ ≤ C := (le_max_right _ _).trans hC
  have hC0 : 0 < C := by linarith
  have h1 := h Ω P φ hφ t ht ht' C hCa
  have h2 := h' t (by linarith) ht' C hCb
  have h3 : ((eOf t - e1 t / C + c * (relDefect P t φ + nearElast P φ) + C / 2 * nearElast P φ - K / C ^ 2 : ℝ) : EReal) ≤ ((eOf t - e1 t / C + K₁ / C ^ 2 + K' / C ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_add _ (K' / C ^ 2)]; exact (h1.trans he).trans (add_le_add_left h2 _)
  have h4 := EReal.coe_le_coe_iff.1 h3
  have n1 := relDefect_nonneg P t φ
  have n2 := nearElast_nonneg P φ
  have h5 : K' / C ^ 2 ≤ |K'| / C ^ 2 := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
  have e : S / C ^ 2 = K / C ^ 2 + K₁ / C ^ 2 + |K'| / C ^ 2 := by simp only [S]; ring
  have n3 : 0 ≤ c * nearElast P φ := by positivity
  have n4 : 0 ≤ C / 2 * nearElast P φ := by positivity
  have n5 : 0 ≤ c * relDefect P t φ := by positivity
  have h6 : c * relDefect P t φ ≤ S / C ^ 2 := by rw [e]; linarith
  have h7 : C / 2 * nearElast P φ ≤ S / C ^ 2 := by rw [e]; linarith
  constructor
  · have h8 : relDefect P t φ ≤ S / c / C ^ 2 := by
      rw [div_right_comm, le_div_iff₀ hc]; linarith
    refine h8.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · have h8 : nearElast P φ ≤ 2 * S / C ^ 3 := by
      rw [le_div_iff₀ (by positivity)] at h7 ⊢
      nlinarith
    have h9 : 0 ≤ S / c := by positivity
    exact h8.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

lemma tOf_anti {r s : ℝ} (h : r ≤ s) : tOf s ≤ tOf r := by
  rw [tOf, tOf]
  have := Real.sqrt_le_sqrt (show 36 - 282 * s ≤ 36 - 282 * r by linarith)
  linarith

/-- **Theorem 9.5.** Let `10/141 ≤ r ≤ r₁ < 16/141` and `C` large. Then `inf_{𝒲_M} E_{r,C} = e(r) - e₁(t(r))/C + O(C⁻²)`, and if
`E_{r,C}(φ) ≤ inf_{𝒲_M} E_{r,C} + K'/C²`, then `𝔼|p(a)|² ≤ K/C²` and `𝔼(Lu)² ≤ K/C³`. -/
theorem theorem_9_5 {M : ℝ} (hM : 1 ≤ M) {r₁ : ℝ} (h0 : 10 / 141 ≤ r₁) (h1 : r₁ < 16 / 141) (K' : ℝ) : ∃ K C₀ : ℝ, ∀ r : ℝ, 10 / 141 ≤ r → r ≤ r₁ → ∀ C : ℝ, C₀ ≤ C →
    (((eOf (tOf r) - e1 (tOf r) / C - K / C ^ 2 : ℝ) : EReal) ≤ infW M r C ∧ infW M r C ≤ ((eOf (tOf r) - e1 (tOf r) / C + K / C ^ 2 : ℝ) : EReal)) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (φ : Ω → ℝ), InW P M φ →
      energyC P r C φ ≤ infW M r C + ((K' / C ^ 2 : ℝ) : EReal) → relDefect P (tOf r) φ ≤ K / C ^ 2 ∧ nearElast P φ ≤ K / C ^ 3 := by
  have ht := (tOf_mem h0 h1).1
  obtain ⟨K, C₀, hK, hC₀, h⟩ := theorem_9_5_t hM ht
  obtain ⟨K₂, C₂, hK₂, hC₂, h2⟩ := theorem_9_5_near_t.{u} hM ht K'
  refine ⟨K + K₂, max C₀ C₂, fun r hr hr' C hC => ?_⟩
  have hCa : C₀ ≤ C := (le_max_left _ _).trans hC
  have hCb : C₂ ≤ C := (le_max_right _ _).trans hC
  have hC0 : 0 < C := by linarith
  have e : rOf (tOf r) = r := rOf_tOf (by linarith)
  have t1 : tOf r₁ ≤ tOf r := tOf_anti hr'
  have t2 := (tOf_mem hr (by linarith)).2
  have a1 := h (tOf r) t1 t2 C hCa
  rw [e] at a1
  have e3 : (K + K₂) / C ^ 2 = K / C ^ 2 + K₂ / C ^ 2 := add_div _ _ _
  have e4 : 0 ≤ K₂ / C ^ 2 := by positivity
  refine ⟨⟨(EReal.coe_le_coe_iff.2 (by rw [e3]; linarith)).trans a1.1, a1.2.trans (EReal.coe_le_coe_iff.2 (by rw [e3]; linarith))⟩, fun Ω _ _ _ P _ _ φ hφ he => ?_⟩
  have a2 := h2 Ω P φ hφ (tOf r) t1 t2 C hCb
  rw [e] at a2
  obtain ⟨b1, b2⟩ := a2 he
  exact ⟨b1.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)), b2.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
end Dodecagonal
