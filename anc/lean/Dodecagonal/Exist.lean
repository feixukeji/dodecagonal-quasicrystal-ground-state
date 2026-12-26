import Dodecagonal.Limit

/-! # Theorem 1.2 (b): existence of ground states and convergence to the quasicrystals -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal InnerProductSpace

lemma liminf_add_ge (u v : ℕ → ℝ≥0∞) : liminf u atTop + liminf v atTop ≤ liminf (fun n => u n + v n) atTop := by
  rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat]
  have hm : ∀ w : ℕ → ℝ≥0∞, Monotone fun n => ⨅ i ≥ n, w i := fun w a b hab =>
    le_iInf₂ fun i hi => iInf₂_le i (le_trans hab hi)
  rw [ENNReal.iSup_add_iSup_of_monotone (hm u) (hm v)]
  exact iSup_mono fun n => le_iInf₂ fun i hi => add_le_add (iInf₂_le i hi) (iInf₂_le i hi)

/-- the law of a stationary field with continuous sample functions and finite fourth moment -/
structure Law (μ : ProbabilityMeasure Path) : Prop where
  inv : VAddInvariantMeasure ℂ Path (μ : Measure Path)
  mem : MemLp Path.f₀ 4 (μ : Measure Path)

/-- the infimum of the energy over the stationary fields; `Emin_le` shows that it is a lower bound for fields on
arbitrary probability spaces, `exists_ground_state` that it is attained -/
noncomputable def Emin (r C : ℝ) : EReal := ⨅ (μ : ProbabilityMeasure Path) (_ : Law μ), energyC (μ : Measure Path) r C Path.f₀

/-- the energy as a number in `[0,∞]`, shifted by one -/
noncomputable def GE (μ : ProbabilityMeasure Path) (r C : ℝ) : ℝ≥0∞ := ENNReal.ofReal C * elast (μ : Measure Path) Path.f₀ + potE (μ : Measure Path) r

lemma energyC_GE {μ : ProbabilityMeasure Path} (h : Law μ) {r C : ℝ} (hr : 0 ≤ r) :
    energyC (μ : Measure Path) r C Path.f₀ + 1 = (GE μ r C : EReal) := by
  have := h.inv
  have h1 := energyF_ge h.mem hr
  rw [energyC, GE, potE_eq h.mem hr, add_assoc, EReal.coe_ennreal_add]
  congr 1
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith), EReal.coe_add]; rfl

lemma energyC_le_GE {μ ν : ProbabilityMeasure Path} (h : Law μ) (h' : Law ν) {r C : ℝ} (hr : 0 ≤ r) :
    GE μ r C ≤ GE ν r C → energyC (μ : Measure Path) r C Path.f₀ ≤ energyC (ν : Measure Path) r C Path.f₀ := by
  intro h1
  have h2 : energyC (μ : Measure Path) r C Path.f₀ + 1 ≤ energyC (ν : Measure Path) r C Path.f₀ + 1 := by
    rw [energyC_GE h hr, energyC_GE h' hr]; exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h1
  have e : ∀ a : EReal, a + 1 - 1 = a := fun a => by
    induction a with
    | bot => rfl
    | top => rfl
    | coe a => norm_cast; ring_nf
  have := EReal.sub_le_sub h2 (le_refl (1 : EReal))
  rwa [e, e] at this

section any
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ}

lemma lint_ne_top (hf : MemLp f 4 P) (h : elast P f ≠ ∞) : ∫⁻ k, ENNReal.ofReal (Rsym k) ∂(spm P f) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) h, ENNReal.ofReal_ne_top⟩) (lintegral_Rsym_le hf)

/-- a field with finite elastic energy has a law on path space with the same energies -/
lemma law_of (hf : MemLp f 4 P) (h : elast P f ≠ ∞) : ∃ Φ : Ω → Path, Measurable Φ ∧ ∃ μ : ProbabilityMeasure Path,
    (μ : Measure Path) = P.map Φ ∧ Law μ ∧ (∀ r C, energyC (μ : Measure Path) r C Path.f₀ = energyC P r C f) ∧
    ∀ᵐ ω ∂P, ∀ᵐ x : ℂ, f (x +ᵥ ω) = Φ ω x := by
  obtain ⟨Φ, h1, h2, h3⟩ := path_model hf (elastic_of_lt hf (lint_ne_top hf h))
  have hm := Path.f₀_continuous.measurable
  have i1 := map_prob (P := P) h1
  have i2 := map_inv (P := P) h1 h2
  have h4 := map_memLp h1 hm h3 hf
  refine ⟨Φ, h1, ⟨P.map Φ, i1⟩, rfl, ⟨i2, h4⟩, fun r C => ?_, ?_⟩
  · have e1 : spm (P.map Φ) Path.f₀ = spm P f :=
      ((map_spectral h1 h2 hm h3).2 (by rw [spm_eq hf]; exact isSpectral_specF hf)).spm_eq
    simp only [ProbabilityMeasure.coe_mk]
    rw [energyC, energyC, elast, elast, e1, map_energy h1 hm h3]
  · filter_upwards [ae_orbit h3] with ω hω
    filter_upwards [hω] with x hx
    rw [hx, h2, Path.f₀_vadd]

/-- `Emin` is a lower bound for the energy of every stationary field. -/
theorem Emin_le (hf : MemLp f 4 P) (r : ℝ) {C : ℝ} (hC : 0 < C) : Emin r C ≤ energyC P r C f := by
  by_cases h : elast P f = ∞
  · rw [energyC, h, ENNReal.mul_top (by simpa using hC), EReal.coe_ennreal_top, EReal.top_add_coe]; exact le_top
  · obtain ⟨Φ, -, μ, -, h2, h3, -⟩ := law_of hf h
    rw [← h3]; exact iInf₂_le μ h2
end any

/-- the zero field -/
noncomputable def zeroLaw : ProbabilityMeasure Path := ⟨Measure.dirac 0, inferInstance⟩

lemma vadd_zero_path (x : ℂ) : x +ᵥ (0 : Path) = 0 := Path.ext fun y => by rw [Path.vadd_apply]; rfl

lemma zeroLaw_law : Law zeroLaw := by
  refine ⟨⟨fun c s hs => ?_⟩, ?_⟩
  · have h1 : MeasurableSet ((fun x : Path => c +ᵥ x) ⁻¹' s) := measurable_const_vadd c hs
    change Measure.dirac (0 : Path) _ = Measure.dirac (0 : Path) _
    rw [Measure.dirac_apply' _ h1, Measure.dirac_apply' _ hs]
    have e : (0 : Path) ∈ (fun x : Path => c +ᵥ x) ⁻¹' s ↔ (0 : Path) ∈ s := by
      rw [Set.mem_preimage, vadd_zero_path]
    by_cases h : (0 : Path) ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (e.1 h'))]
  · refine MemLp.of_bound (C := 0) Path.f₀_continuous.measurable.aestronglyMeasurable ?_
    change ∀ᵐ x ∂(Measure.dirac (0 : Path)), _
    rw [ae_dirac_iff (measurableSet_le Path.f₀_continuous.measurable.norm measurable_const)]
    simp [Path.f₀, Path.zero_apply]

lemma zeroLaw_energy (r C : ℝ) : energyC (zeroLaw : Measure Path) r C Path.f₀ = 0 := by
  have := zeroLaw_law.inv
  have h0 : Path.f₀ (0 : Path) = 0 := rfl
  have h1 : IsSpectral (zeroLaw : Measure Path) Path.f₀ 0 := by
    refine ⟨inferInstance, fun x => ?_⟩
    change _ = ((∫ ω, Path.f₀ ω * Path.f₀ (x +ᵥ ω) ∂(Measure.dirac (0 : Path)) : ℝ) : ℂ)
    rw [integral_dirac, h0]; simp
  have h2 : elast (zeroLaw : Measure Path) Path.f₀ = 0 := by rw [elast, h1.spm_eq]; simp
  have h3 : energyF (zeroLaw : Measure Path) r Path.f₀ = 0 := by
    change ∫ ω, (r * Path.f₀ ω ^ 2 - Path.f₀ ω ^ 3 + Path.f₀ ω ^ 4) ∂(Measure.dirac (0 : Path)) = 0
    rw [integral_dirac, h0]; ring
  rw [energyC, h2, h3]; simp

lemma energyC_mono_C {μ : ProbabilityMeasure Path} (hμ : Law μ) {r C e : ℝ}
    (h : energyC (μ : Measure Path) r C Path.f₀ ≤ e) : energyF (μ : Measure Path) r Path.f₀ ≤ e := by
  have := hμ.inv
  have := (energyF_le_energyC (P := (μ : Measure Path)) (f := Path.f₀) r C).trans h
  exact_mod_cast this

/-- a priori bounds for fields with nonpositive energy -/
lemma law_bounds {μ : ProbabilityMeasure Path} (h : Law μ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 < C)
    (he : energyC (μ : Measure Path) r C Path.f₀ ≤ (0 : ℝ)) :
    elast (μ : Measure Path) Path.f₀ ≤ ENNReal.ofReal (1 / C) ∧
    ∫⁻ g, ENNReal.ofReal (Path.f₀ g ^ 4) ∂(μ : Measure Path) ≤ ENNReal.ofReal 1 ∧
    ∫⁻ k, ENNReal.ofReal (Rsym k) ∂(spm (μ : Measure Path) Path.f₀) ≤ ENNReal.ofReal (9 / C + 6561) := by
  have := h.inv
  have hf := h.mem
  have h0 := energyC_mono_C h he
  have h2 := m2_lt_one hf hr h0
  have h1 := elast_le hf hr hC he
  refine ⟨h1, lint4 hf ?_, (lintegral_Rsym_le hf).trans ?_⟩
  · have h3 : (∫ ω, Path.f₀ ω ^ 4 ∂(μ : Measure Path)) / 2 - (∫ ω, Path.f₀ ω ^ 2 ∂(μ : Measure Path)) / 2 ≤ energyF (μ : Measure Path) r Path.f₀ := by
      rw [energyF, ← integral_div, ← integral_div, ← integral_sub ((int4 hf).div_const _) ((int2 hf).div_const _)]
      exact integral_mono (((int4 hf).div_const _).sub ((int2 hf).div_const _))
        ((((int2 hf).const_mul r).sub (int3 hf)).add (int4 hf)) fun ω => pot_ge r (Path.f₀ ω) hr
    linarith
  · rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
    refine add_le_add ?_ (ENNReal.ofReal_le_ofReal (by linarith))
    calc 9 * elast (μ : Measure Path) Path.f₀ ≤ 9 * ENNReal.ofReal (1 / C) := by gcongr
      _ = _ := by
        rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-- **Compactness.** -/
theorem law_compact {P : ℕ → ProbabilityMeasure Path} (hP : ∀ n, Law (P n)) {K : ℝ}
    (hK : ∀ n, ∫⁻ k, ENNReal.ofReal (Rsym k) ∂(spm (P n : Measure Path) Path.f₀) ≤ ENNReal.ofReal K) :
    ∃ (P₀ : ProbabilityMeasure Path) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 P₀) := by
  have ht := path_tight (𝒮 := Set.range P) (K := K) (by
    rintro _ ⟨n, rfl⟩; exact ⟨(hP n).inv, (hP n).mem, hK n⟩)
  obtain ⟨P₀, -, φ, h1, h2⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq (x := P)
    fun n => subset_closure ⟨n, rfl⟩
  exact ⟨P₀, φ, h1, h2⟩

/-- **Existence of ground states**: for `r ≥ 0`, `C > 0` the energy attains its minimum over the stationary fields. -/
theorem exists_ground_state {r C : ℝ} (hr : 0 ≤ r) (hC : 0 < C) :
    ∃ μ : ProbabilityMeasure Path, Law μ ∧ energyC (μ : Measure Path) r C Path.f₀ = Emin r C := by
  let T : Set ℝ≥0∞ := {a | ∃ μ, Law μ ∧ energyC (μ : Measure Path) r C Path.f₀ ≤ (0 : ℝ) ∧ GE μ r C = a}
  have hz : energyC (zeroLaw : Measure Path) r C Path.f₀ ≤ (0 : ℝ) := by rw [zeroLaw_energy]; exact le_of_eq EReal.coe_zero.symm
  have hT : T.Nonempty := ⟨_, zeroLaw, zeroLaw_law, hz, rfl⟩
  obtain ⟨u, -, hu, huT⟩ := exists_seq_tendsto_sInf hT (OrderBot.bddBelow T)
  choose P h1 h2 h3 using huT
  have hb := fun n => law_bounds (h1 n) hr hC (h2 n)
  obtain ⟨P₀, φ, hφ, hlim⟩ := law_compact h1 fun n => (hb n).2.2
  obtain ⟨i0, m0, l1, l2, -⟩ := lsc hlim (fun n => (h1 _).inv) le_rfl fun n => (hb _).2.1
  have hL : Law P₀ := ⟨i0, m0⟩
  have hG : GE P₀ r C ≤ sInf T := by
    have h4 : Tendsto (fun n => GE (P (φ n)) r C) atTop (𝓝 (sInf T)) := by
      simp only [h3]; exact hu.comp hφ.tendsto_atTop
    rw [← h4.liminf_eq, GE]
    refine le_trans (add_le_add ?_ (l2 r hr)) (liminf_add_ge _ _)
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    exact mul_le_mul_right l1 _
  refine ⟨P₀, hL, le_antisymm (le_iInf₂ fun ν hν => ?_) (iInf₂_le P₀ hL)⟩
  rcases le_total (energyC (ν : Measure Path) r C Path.f₀) (0 : ℝ) with h | h
  · exact energyC_le_GE hL hν hr (hG.trans (sInf_le ⟨ν, hν, h, rfl⟩))
  · exact (energyC_le_GE hL zeroLaw_law hr (hG.trans (sInf_le ⟨zeroLaw, zeroLaw_law, hz, rfl⟩))).trans (hz.trans h)

/-- the quasicrystal is a competitor -/
lemma Emin_le_eOf (t : ℝ) {C : ℝ} (hC : 0 < C) : Emin (rOf t) C ≤ (eOf t : ℝ) := by
  obtain ⟨-, h1, h2, h3, -⟩ := theorem_1_1_existence t (w := 1) norm_one
  refine (Emin_le h1 (rOf t) hC).trans ?_
  rw [energyC_sharp h1 h2, h3]

lemma rOf_nonneg {t : ℝ} (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) : 0 ≤ rOf t := by unfold rOf; nlinarith

/-- Sequences of laws whose energies approach `e(r)` while `C → ∞` converge, along a subsequence, to a mixture of
quasicrystals. -/
theorem seq_limit {t : ℝ} (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) {P : ℕ → ProbabilityMeasure Path} (hP : ∀ n, Law (P n))
    {C : ℕ → ℝ} (hC : ∀ n : ℕ, (n : ℝ) + 1 ≤ C n)
    (hE : ∀ n : ℕ, energyC (P n : Measure Path) (rOf t) (C n) Path.f₀ ≤ ((eOf t + -eOf t / (n + 1) : ℝ) : EReal)) :
    ∃ (P₀ : ProbabilityMeasure Path) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 P₀) ∧
      (∀ᵐ g ∂(P₀ : Measure Path), g ∈ QCset t) ∧
      ∀ e : ℝ, (∀ n, energyF (P n : Measure Path) (rOf t) Path.f₀ ≤ e) → eOf t ≤ e := by
  have hr := rOf_nonneg h4 h5
  have hneg := eOf_neg h4
  have hCp : ∀ n, 0 < C n := fun n => lt_of_lt_of_le (by positivity) (hC n)
  have hle : ∀ n : ℕ, eOf t + -eOf t / (n + 1) ≤ 0 := fun n => by
    have : -eOf t / ((n : ℝ) + 1) ≤ -eOf t := div_le_self (by linarith) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    linarith
  have hb := fun n => law_bounds (hP n) hr (hCp n) ((hE n).trans (EReal.coe_le_coe_iff.2 (hle n)))
  have hK : ∀ n, ∫⁻ k, ENNReal.ofReal (Rsym k) ∂(spm (P n : Measure Path) Path.f₀) ≤ ENNReal.ofReal (9 + 6561) := fun n => by
    refine (hb n).2.2.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 9 / C n ≤ 9 := div_le_self (by norm_num) (by linarith [hC n, (Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    linarith
  obtain ⟨P₀, φ, hφ, hlim⟩ := law_compact hP hK
  obtain ⟨i0, m0, l1, l2, -⟩ := lsc hlim (fun n => (hP _).inv) le_rfl fun n => (hb _).2.1
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hinv : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφt
  have hel : elast (P₀ : Measure Path) Path.f₀ = 0 := by
    refine le_antisymm (l1.trans ?_) zero_le
    have h6 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((φ n : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal hinv
      rwa [ENNReal.ofReal_zero] at this
    rw [← h6.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    refine (hb (φ n)).1.trans (ENNReal.ofReal_le_ofReal ?_)
    exact one_div_le_one_div_of_le (by positivity) (hC _)
  have hs : SharpField (P₀ : Measure Path) Path.f₀ := (elast_eq_zero m0).1 hel
  have key : ∀ u : ℕ → ℝ, ∀ e : ℝ, Tendsto u atTop (𝓝 e) → (∀ n, energyF (P (φ n) : Measure Path) (rOf t) Path.f₀ ≤ u n) →
      energyF (P₀ : Measure Path) (rOf t) Path.f₀ ≤ e := by
    intro u e hu hle
    have h7 := l2 (rOf t) hr
    have h8 : Tendsto (fun n => ENNReal.ofReal (u n + 1)) atTop (𝓝 (ENNReal.ofReal (e + 1))) := ENNReal.tendsto_ofReal (hu.add_const 1)
    have h9 : potE (P₀ : Measure Path) (rOf t) ≤ ENNReal.ofReal (e + 1) := by
      refine h7.trans ?_
      rw [← h8.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
      have := (hP (φ n)).inv
      change potE (P (φ n) : Measure Path) (rOf t) ≤ _
      rw [potE_eq (hP (φ n)).mem hr]
      exact ENNReal.ofReal_le_ofReal (by linarith [hle n])
    rw [potE_eq m0 hr] at h9
    have h10 : 0 ≤ e + 1 := by
      refine ge_of_tendsto (hu.add_const 1) (Eventually.of_forall fun n => ?_)
      have := (hP (φ n)).inv
      linarith [hle n, energyF_ge (hP (φ n)).mem hr]
    have := (ENNReal.ofReal_le_ofReal_iff h10).1 h9
    linarith
  have hlow := path_lower_a m0 hs h4 h5
  have hup : energyF (P₀ : Measure Path) (rOf t) Path.f₀ ≤ eOf t := by
    refine key (fun n => eOf t + -eOf t / ((φ n : ℝ) + 1)) _ ?_ fun n => energyC_mono_C (hP _) (hE (φ n))
    have := (hinv.const_mul (-eOf t)).const_add (eOf t)
    simpa only [mul_zero, add_zero, mul_one_div] using this
  refine ⟨P₀, φ, hφ, hlim, (path_eq_a m0 hs h4 h5).1 (le_antisymm hup hlow), fun e he => ?_⟩
  exact hlow.trans (key (fun _ => e) e tendsto_const_nhds fun n => he _)

/-- **Theorem 1.2 (b), first part**: `min E_{r,C} → e(r)` as `C → ∞`. -/
theorem theorem_1_2_b_energy {t : ℝ} (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₀ > 0, ∀ C ≥ C₀, ((eOf t - ε : ℝ) : EReal) ≤ Emin (rOf t) C ∧ Emin (rOf t) C ≤ (eOf t : ℝ) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n : ℕ, ∃ C : ℝ, (n : ℝ) + 1 ≤ C ∧ ∃ μ : ProbabilityMeasure Path, Law μ ∧
      energyC (μ : Measure Path) (rOf t) C Path.f₀ < ((eOf t - ε : ℝ) : EReal) := by
    intro n
    obtain ⟨C, hC, h⟩ := hcon ((n : ℝ) + 1) (by positivity)
    have hCp : 0 < C := lt_of_lt_of_le (by positivity) hC
    have h2 : Emin (rOf t) C < ((eOf t - ε : ℝ) : EReal) := by
      by_contra h3
      exact absurd (Emin_le_eOf t hCp) (not_le.2 (h (not_lt.1 h3)))
    simp only [Emin, iInf_lt_iff] at h2
    obtain ⟨μ, hμ, h3⟩ := h2
    exact ⟨C, hC, μ, hμ, h3⟩
  choose C hC P hP hE using h1
  have hneg := eOf_neg h4
  obtain ⟨-, -, -, -, -, h⟩ := seq_limit h4 h5 hP hC fun n => (hE n).le.trans (EReal.coe_le_coe_iff.2 (by
    have : 0 ≤ -eOf t / ((n : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
    linarith))
  have := h (eOf t - ε) fun n => energyC_mono_C (hP n) (hE n).le
  linarith

/-- the squared distance in `L²` of a ball -/
noncomputable def dist2 (R : ℝ) (g h : Path) : ℝ := ∫ x in Metric.closedBall (0 : ℂ) R, (g x - h x) ^ 2

lemma dist2_cont (R : ℝ) (h : Path) : Continuous fun g => dist2 R g h := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  set K := Metric.closedBall (0 : ℂ) R with hK
  have hKc : IsCompact K := isCompact_closedBall 0 R
  have hu : ∀ᶠ g' : Path in 𝓝 g, ∀ x ∈ K, dist (g x) (g' x) < 1 := by
    have := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn (F := fun g' : C(ℂ, ℝ) => g')
      (f := (g : C(ℂ, ℝ))) (p := 𝓝 (g : C(ℂ, ℝ)))).1 tendsto_id K hKc
    exact Metric.tendstoUniformlyOn_iff.1 this 1 one_pos
  have hci : IntegrableOn (fun x => (|g x - h x| + 1) ^ 2) K :=
    ((((map_continuous g).sub (map_continuous h)).abs.add continuous_const).pow 2).continuousOn.integrableOn_compact hKc
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (|g x - h x| + 1) ^ 2) ?_ ?_ hci ?_
  · exact Eventually.of_forall fun g' => (((map_continuous g').sub (map_continuous h)).pow 2).aestronglyMeasurable
  · filter_upwards [hu] with g' hg'
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (g' x - h x)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h1 := (hg' x hx).le
    rw [Real.dist_eq, abs_sub_comm] at h1
    calc |g' x - h x| = |(g' x - g x) + (g x - h x)| := by congr 1; ring
      _ ≤ |g' x - g x| + |g x - h x| := abs_add_le _ _
      _ ≤ _ := by linarith
  · exact Eventually.of_forall fun x => (((Path.continuous_eval x).sub continuous_const).pow 2).tendsto g

/-- the sample functions at distance at least `η` from all quasicrystals of amplitude `t` -/
def farSet (t R η : ℝ) : Set Path := {g | ∀ p, η ^ 2 ≤ dist2 R g (qcPath t p)}

lemma farSet_closed (t R η : ℝ) : IsClosed (farSet t R η) := by
  have : farSet t R η = ⋂ p, {g | η ^ 2 ≤ dist2 R g (qcPath t p)} := by ext g; simp [farSet]
  rw [this]
  exact isClosed_iInter fun p => isClosed_le continuous_const (dist2_cont R _)

lemma farSet_disj {t R η : ℝ} (hη : 0 < η) {g : Path} (hg : g ∈ QCset t) : g ∉ farSet t R η := by
  obtain ⟨p, rfl⟩ := hg
  intro h
  have h1 := h p
  have : dist2 R (qcPath t p) (qcPath t p) = 0 := by simp [dist2]
  rw [this] at h1
  nlinarith

/-- Theorem 1.2 (b) on path space -/
theorem path_1_2_b {t : ℝ} (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) (R : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ C₀ > 0, ∃ δ > 0, ∀ C ≥ C₀, ∀ μ : ProbabilityMeasure Path, Law μ →
      energyC (μ : Measure Path) (rOf t) C Path.f₀ ≤ Emin (rOf t) C + (δ : ℝ) →
      (μ : Measure Path) (farSet t R η) ≤ ENNReal.ofReal ε := by
  by_contra hcon
  push Not at hcon
  have hneg := eOf_neg h4
  have h1 : ∀ n : ℕ, ∃ C : ℝ, (n : ℝ) + 1 ≤ C ∧ ∃ μ : ProbabilityMeasure Path, Law μ ∧
      energyC (μ : Measure Path) (rOf t) C Path.f₀ ≤ ((eOf t + -eOf t / (n + 1) : ℝ) : EReal) ∧
      ENNReal.ofReal ε < (μ : Measure Path) (farSet t R η) := by
    intro n
    obtain ⟨C, hC, μ, hμ, h, h'⟩ := hcon ((n : ℝ) + 1) (by positivity) (-eOf t / (n + 1)) (div_pos (by linarith) (by positivity))
    have hCp : 0 < C := lt_of_lt_of_le (by positivity) hC
    refine ⟨C, hC, μ, hμ, h.trans ?_, h'⟩
    rw [EReal.coe_add]
    exact add_le_add_left (Emin_le_eOf t hCp) _
  choose C hC P hP hE hfar using h1
  obtain ⟨P₀, φ, -, hlim, h0, -⟩ := seq_limit h4 h5 hP hC hE
  have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (farSet_closed t R η)
  have h3 : (P₀ : Measure Path) (farSet t R η) = 0 := by
    refine measure_mono_null (fun g hg => ?_) h0
    exact fun h => farSet_disj hη h hg
  rw [h3] at h2
  have h6 : ENNReal.ofReal ε ≤ limsup (fun n => ((P ∘ φ) n : Measure Path) (farSet t R η)) atTop :=
    le_limsup_of_frequently_le (Eventually.of_forall fun n => (hfar (φ n)).le).frequently (by isBoundedDefault)
  have h7 := h6.trans h2
  have : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  exact this (le_antisymm h7 zero_le)

/-- a function whose distance from all quasicrystals exceeds `η` -/
def Far (t R η : ℝ) (φ : ℂ → ℝ) : Prop := ENNReal.ofReal η < ⨅ (w : Circle) (l : IV →+ Real.Angle),
  eLpNorm (fun x : ℂ => φ x - t * Psi (w : ℂ) l x) 2 (volume.restrict (Metric.closedBall 0 R))

lemma Far.lt {t R η : ℝ} {φ : ℂ → ℝ} (h : Far t R η φ) (w : Circle) (l : IV →+ Real.Angle) :
    ENNReal.ofReal η < eLpNorm (fun x : ℂ => φ x - t * Psi (w : ℂ) l x) 2 (volume.restrict (Metric.closedBall 0 R)) := by
  unfold Far at h
  generalize hF : (fun (w : Circle) (l : IV →+ Real.Angle) =>
    eLpNorm (fun x : ℂ => φ x - t * Psi (w : ℂ) l x) 2 (volume.restrict (Metric.closedBall 0 R))) = F
  have e : ∀ (w : Circle) (l : IV →+ Real.Angle), eLpNorm (fun x : ℂ => φ x - t * Psi (w : ℂ) l x) 2 (volume.restrict (Metric.closedBall 0 R)) = F w l :=
    fun w l => by rw [← hF]
  simp only [e] at h ⊢
  exact lt_of_lt_of_le h ((iInf_le (fun w => ⨅ l, F w l) w).trans (iInf_le (fun l => F w l) l))

lemma psi_ae {t : ℝ} {φ : ℂ → ℝ} {g : Path} (p : Circle × UnitAddTorus (Fin 4)) (s : Set ℂ) (hφ : ∀ᵐ x : ℂ, φ x = g x) :
    (fun x : ℂ => φ x - t * Psi (p.1 : ℂ) (homT p.2) x) =ᵐ[volume.restrict s] fun x : ℂ => g x - qcPath t p x := by
  filter_upwards [ae_restrict_of_ae hφ] with x hx
  rw [hx]; rfl

lemma far_mem {t R η : ℝ} (hη : 0 < η) {φ : ℂ → ℝ} {g : Path} (hφ : ∀ᵐ x : ℂ, φ x = g x) (h : Far t R η φ) : g ∈ farSet t R η := by
  intro p
  have h8 : ENNReal.ofReal η < eLpNorm (fun x : ℂ => φ x - t * Psi (p.1 : ℂ) (homT p.2) x) 2 (volume.restrict (Metric.closedBall 0 R)) :=
    h.lt p.1 (homT p.2)
  have h9 : eLpNorm (fun x : ℂ => φ x - t * Psi (p.1 : ℂ) (homT p.2) x) 2 (volume.restrict (Metric.closedBall 0 R))
      = eLpNorm (fun x : ℂ => g x - qcPath t p x) 2 (volume.restrict (Metric.closedBall 0 R)) :=
    eLpNorm_congr_ae (psi_ae p _ hφ)
  rw [h9] at h8
  have hcont : Continuous fun x : ℂ => g x - qcPath t p x := (map_continuous g).sub (map_continuous (qcPath t p))
  have hi : IntegrableOn (fun x : ℂ => (g x - qcPath t p x) ^ 2) (Metric.closedBall 0 R) :=
    (hcont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hL : MemLp (fun x : ℂ => g x - qcPath t p x) 2 (volume.restrict (Metric.closedBall 0 R)) :=
    (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 hi
  have h10 : eLpNorm (fun x : ℂ => g x - qcPath t p x) 2 (volume.restrict (Metric.closedBall 0 R)) = ENNReal.ofReal (√(dist2 R g (qcPath t p))) := by
    rw [hL.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    congr 1
    rw [Real.sqrt_eq_rpow, dist2]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]
  rw [h10, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη.le] at h8
  exact ((Real.lt_sqrt hη.le).1 h8).le

lemma far_measure {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Ω → ℝ} (hf : MemLp f 4 P)
    (h : elast P f ≠ ∞) {t R η : ℝ} (hη : 0 < η) : ∃ μ : ProbabilityMeasure Path, Law μ ∧
      (∀ r C, energyC (μ : Measure Path) r C Path.f₀ = energyC P r C f) ∧
      P {ω | Far t R η fun x => f (x +ᵥ ω)} ≤ (μ : Measure Path) (farSet t R η) := by
  obtain ⟨Φ, hΦ, μ, h1, h2, h3, h6⟩ := law_of hf h
  refine ⟨μ, h2, h3, ?_⟩
  rw [h1, Measure.map_apply hΦ (farSet_closed t R η).measurableSet]
  refine measure_mono_ae ?_
  filter_upwards [h6] with ω hω hlt
  exact far_mem hη hω hlt

/-- **Theorem 1.2 (b).** Near minimizers approach the dodecagonal quasicrystals as `C → ∞`, uniformly over all stationary
fields: for every radius `R` and `η, ε > 0` there are `C₀` and `δ > 0` such that every field with
`E_{r,C}(φ) ≤ min E_{r,C} + δ`, `C ≥ C₀`, has `ℙ(inf_{θ,λ} ‖φ - tΨ_{θ,λ}‖_{L²(B_R)} > η) ≤ ε`. -/
theorem theorem_1_2_b {t : ℝ} (h4 : 4 / 141 < t) (h5 : t ≤ 5 / 141) (R : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ C₀ > 0, ∃ δ > 0, ∀ C ≥ C₀, ∀ {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (f : Ω → ℝ), MemLp f 4 P →
      energyC P (rOf t) C f ≤ Emin (rOf t) C + (δ : ℝ) →
      P {ω | Far t R η fun x => f (x +ᵥ ω)} ≤ ENNReal.ofReal ε := by
  obtain ⟨C₀, hC₀, δ, hδ, h⟩ := path_1_2_b h4 h5 R hη hε
  refine ⟨C₀, hC₀, δ, hδ, fun C hC {Ω} _ _ _ P _ _ f hf hE => ?_⟩
  have hCp : 0 < C := lt_of_lt_of_le hC₀ hC
  have hfin : elast P f ≠ ∞ := by
    have h1 : energyC P (rOf t) C f ≤ ((eOf t + δ : ℝ) : EReal) := by
      rw [EReal.coe_add]; exact hE.trans (add_le_add_left (Emin_le_eOf t hCp) _)
    have h2 := (energyC_le_iff.1 h1).1
    intro h3
    rw [h3, ENNReal.mul_top (by simpa using hCp)] at h2
    exact h2 rfl
  obtain ⟨μ, h2, h3, h6⟩ := far_measure hf hfin (t := t) (R := R) hη
  exact h6.trans (h C hC μ h2 (by rw [h3]; exact hE))

end Dodecagonal
