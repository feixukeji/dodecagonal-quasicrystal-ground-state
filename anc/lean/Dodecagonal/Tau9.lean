import Dodecagonal.Tau8
import Dodecagonal.Fields
import Dodecagonal.OpCoe

/-! # Lemma 3.1, Lemma 3.2 and Theorem 4.1 for ergodic fields -/

namespace Dodecagonal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace
open Rep
attribute [local irreducible] starSet M4 M2 M3 at4

/-- the zero-sum quadruples on the two circles -/
def RR : Set W4 := {x | (∀ i, x i ∈ Kset) ∧ ∑ i, x i = 0}
lemma RR_ms : MeasurableSet RR := by
  have : RR = (⋂ i, (fun x : W4 => x i) ⁻¹' Kset) ∩ {x : W4 | ∑ i, x i = 0} := by ext x; simp [RR]
  rw [this]
  exact (MeasurableSet.iInter fun i => measurable_pi_apply i Kset_ms).inter
    (measurableSet_eq_fun (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i) measurable_const)

/-- `ZZ j` are the quadruples in `RR` with `k_j = -k_0` -/
def ZZ (j : Fin 4) : Set W4 := {x | x ∈ RR ∧ x j = -x 0}
lemma ZZ_ms (j : Fin 4) : MeasurableSet (ZZ j) := RR_ms.inter (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply 0).neg)

/-- The defining properties of the fourth-order spectral measure `τ = h · m` of the field `f`: a finite complex measure,
written as a density `h` with respect to a finite positive measure `m`. Here `F` is the spectral measure of `f`. -/
structure IsTau {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] (P : Measure Ω) (f : Ω → ℝ) (F : Measure ℂ) (m : Measure W4) (h : W4 → ℂ) : Prop where
  finite : IsFiniteMeasure m
  int : Integrable h m
  /-- `τ` is carried by the zero-sum quadruples -/
  carried : ∀ A, MeasurableSet A → Disjoint A RR → ∫ x in A, h x ∂m = 0
  /-- `τ` is invariant under permutations -/
  perm : ∀ (π : Equiv.Perm (Fin 4)) A, MeasurableSet A → ∫ x in (fun x : W4 => fun i => x (π i)) ⁻¹' A, h x ∂m = ∫ x in A, h x ∂m
  /-- (a): fourth moments of the fields `a_i(D) f`, where `a_i` is the Fourier transform of the kernel `w i` -/
  a : ∀ (ν : Fin 4 → Measure ℂ) (_ : ∀ i, SFinite (ν i)) (w : Fin 4 → ℂ → ℂ), (∀ i, Integrable (w i) (ν i)) →
    ∫ ω, ∏ i, (∫ y, w i y * f (y +ᵥ ω) ∂(ν i)) ∂P = ∫ x, (∏ i, ft (ν i) (w i) (x i)) * h x ∂m
  /-- (b): on the set `Z_2` -/
  b2 : ∀ A, MeasurableSet A → ∫ x in A ∩ ZZ 1, h x ∂m = ((F.prod F).real {p | ![p.1, -p.1, p.2, -p.2] ∈ A} : ℂ)
  /-- (b): on the set `Z_3` -/
  b3 : ∀ A, MeasurableSet A → ∫ x in A ∩ ZZ 2, h x ∂m = ((F.prod F).real {p | ![p.1, p.2, -p.1, -p.2] ∈ A} : ℂ)
  /-- (b): on the set `Z_4` -/
  b4 : ∀ A, MeasurableSet A → ∫ x in A ∩ ZZ 3, h x ∂m = ((F.prod F).real {p | ![p.1, p.2, -p.2, -p.1] ∈ A} : ℂ)

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] {f : Lp ℂ 4 P}

lemma ae_orbit_all {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) (ν : Measure ℂ) [SFinite ν] : ∀ᵐ ω ∂P, ∀ᵐ y ∂ν, p (y +ᵥ ω) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hm : Measurable fun z : Ω × ℂ => z.2 +ᵥ z.1 := measurable_snd.vadd measurable_fst
  have h1 : (P.prod ν) ((fun z : Ω × ℂ => z.2 +ᵥ z.1) ⁻¹' N) = 0 := by
    rw [Measure.prod_apply_symm (hm hNm)]
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    exact (measure_preimage_vadd P y N).trans hN0
  have h2 : ∀ᵐ z ∂(P.prod ν), p (z.2 +ᵥ z.1) := by
    rw [ae_iff]; exact measure_mono_null (fun z hz => hN hz) h1
  exact Measure.ae_ae_of_ae_prod h2

theorem op4_coe {ν : Measure ℂ} [SFinite ν] {w : ℂ → ℂ} (hw : Integrable w ν) (g : Lp ℂ 4 P) :
    ((R4 P).op ν w g : Ω → ℂ) =ᵐ[P] fun ω => ∫ y, w y * g (y +ᵥ ω) ∂ν := by
  have h1 := op_coe hw (incl P g)
  rw [← incl_op' ν hw g] at h1
  have h2 := ae_orbit_all (incl_coe g) ν
  filter_upwards [h1, incl_coe ((R4 P).op ν w g), h2] with ω a b c
  rw [← b, a]
  refine integral_congr_ae ?_
  filter_upwards [c] with y hy
  rw [hy]

variable [ErgodicVAdd ℂ Ω P]
lemma tau_inter_Z (S : SheetDec f (Gs f)) {A : Set W4} (hA : MeasurableSet A) (hK : ∀ᵐ k ∂(specF f), k ∈ Kset) :
    tau S (A ∩ ZZ 1) = (((specF f).prod (specF f)).real {p | qZ p ∈ A} : ℂ) := by
  have h0 : ∀ i j s, (A ∩ ZZ 1).indicator (fun _ => (1 : ℂ)) (qJ i j s) * S.D i j s = 0 := by
    intro i j s
    by_cases hD : S.D i j s = 0
    · rw [hD, mul_zero]
    · rw [Set.indicator_of_notMem, zero_mul]
      rintro ⟨-, -, h1⟩
      have h2 := pJ_sum i s
      have h3 : -(pJ i s).2 = - -(pJ i s).1 := h1
      exact (S.supp i j s hD).1 (by rw [← h2]; linear_combination -h3)
  rw [tau, Quad]
  simp only [h0, integral_zero, Finset.sum_const_zero, add_zero]
  have h1 : ∫ p, (A ∩ ZZ 1).indicator (fun _ => (1 : ℂ)) (qZ p) ∂((specF f).prod (specF f)) = ∫ p, ({p | qZ p ∈ A} : Set (ℂ × ℂ)).indicator (fun _ => (1 : ℂ)) p ∂((specF f).prod (specF f)) := by
    refine integral_congr_ae ?_
    have : ∀ᵐ p ∂((specF f).prod (specF f)), p ∈ Gs f := ae_iff.2 (Gs_null hK)
    filter_upwards [this] with p hp
    have h2 : qZ p ∈ ZZ 1 := by
      have := Sup.qZ hp
      exact ⟨⟨this.K, by rw [Fin.sum_univ_four]; exact this.sum⟩, rfl⟩
    by_cases h : qZ p ∈ A
    · rw [Set.indicator_of_mem (⟨h, h2⟩ : qZ p ∈ A ∩ ZZ 1), Set.indicator_of_mem (s := {p | qZ p ∈ A}) h]
    · rw [Set.indicator_of_notMem (fun h' : qZ p ∈ A ∩ ZZ 1 => h h'.1), Set.indicator_of_notMem (s := {p | qZ p ∈ A}) h]
  have h2 : MeasurableSet {p | qZ p ∈ A} := qZ_meas hA
  rw [h1, integral_indicator h2, setIntegral_const, Complex.real_smul, mul_one]

lemma tau_perm (hr : star f = f) (S : SheetDec f (Gs f)) (π : Equiv.Perm (Fin 4)) {A : Set W4} (hA : MeasurableSet A) :
    tau S ((fun x : W4 => fun i => x (π i)) ⁻¹' A) = tau S A := by
  rw [tau, tau, ← Quad_perm hr S π (ind_bm hA)]; rfl
end

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] [ErgodicVAdd ℂ Ω P] {f : Ω → ℝ}

/-- a concrete `τ` together with its description by sheets -/
theorem exists_isTau (hf : MemLp f 4 P) (hs : SharpField P f) : ∃ (S : SheetDec (toL4 hf) (Gs (toL4 hf))) (m : Measure W4) (h : W4 → ℂ),
    IsTau P f (specF (toL4 hf)) m h ∧ ∀ A, MeasurableSet A → tau S A = ∫ x in A, h x ∂m := by
  have hr := toL4_real hf
  have hK := (sharp_iff hf).1 hs
  obtain ⟨S⟩ := exists_dec hr hK
  obtain ⟨m, h, h1, h2, h3⟩ := exists_tau S
  have key : ∀ A, MeasurableSet A → tau S A = ∫ x in A, h x ∂m := by
    intro B hB
    rw [tau, ← h3 _ (ind_bm hB), ← integral_indicator hB]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h : x ∈ B <;> simp [h]
  have hp : ∀ π : Equiv.Perm (Fin 4), Measurable fun x : W4 => fun i => x (π i) := perm_meas
  have hperm : ∀ (π : Equiv.Perm (Fin 4)) A, MeasurableSet A → ∫ x in (fun x : W4 => fun i => x (π i)) ⁻¹' A, h x ∂m = ∫ x in A, h x ∂m := by
    intro π A hA
    rw [← key _ hA, ← key _ (hp π hA), tau_perm hr S π hA]
  have hZ : ∀ A, MeasurableSet A → ∫ x in A ∩ ZZ 1, h x ∂m = (((specF (toL4 hf)).prod (specF (toL4 hf))).real {p | qZ p ∈ A} : ℂ) := by
    intro A hA
    rw [← key _ (hA.inter (ZZ_ms 1)), tau_inter_Z S hA hK]
  have hR : ∀ (π : Equiv.Perm (Fin 4)) (x : W4), (fun i => x (π i)) ∈ RR ↔ x ∈ RR := by
    intro π x
    refine and_congr ⟨fun h i => by simpa using h (π.symm i), fun h i => h _⟩ ?_
    rw [Equiv.sum_comp π x]
  refine ⟨S, m, h, ⟨h1, h2, fun A hA hd => ?_, hperm, fun ν hν w hw => ?_, hZ, fun A hA => ?_, fun A hA => ?_⟩, key⟩
  · rw [← key _ hA, tau, Quad_congr hK S (w' := fun _ => 0 * 1), Quad_smul S 0 (BmW.const 1), zero_mul]
    intro y hy
    rw [Set.indicator_of_notMem, zero_mul]
    exact fun h' => Set.disjoint_left.1 hd h' ⟨hy.K, by rw [Fin.sum_univ_four]; exact hy.sum⟩
  · have h4 := Quad_mult hr S ν hw
    have hb : BmW fun x => ∏ i, ft (ν i) (w i) (x i) := by
      have := rst_bm (m := fun i => ft (ν i) (w i)) (fun i => ⟨(ft_continuous (hw i)).measurable, _, fun k => ft_norm_le k⟩) 0
      have h0 : BmW fun x : W4 => ft (ν 0) (w 0) (x 0) := ⟨((ft_continuous (hw 0)).comp (continuous_apply 0)).measurable, _, fun x => ft_norm_le _⟩
      have h5 := h0.mul this
      refine ⟨Finset.measurable_fun_prod _ fun i _ => ((ft_continuous (hw i)).comp (continuous_apply i)).measurable, h5.bdd.choose, fun x => ?_⟩
      have h6 := h5.bdd.choose_spec x
      rwa [show ft (ν 0) (w 0) (x 0) * rst (fun i => ft (ν i) (w i)) 0 x = ∏ i, ft (ν i) (w i) (x i) from Finset.mul_prod_erase _ (fun i => ft (ν i) (w i) (x i)) (Finset.mem_univ 0)] at h6
    rw [h3 _ hb, ← h4]
    refine integral_congr_ae ?_
    have h7 : ∀ i, ∀ᵐ ω ∂P, (R4 P).op (ν i) (w i) (toL4 hf) ω = ∫ y, w i y * f (y +ᵥ ω) ∂(ν i) := by
      intro i
      have h2 := ae_orbit_all (toL4_coe hf) (ν i)
      filter_upwards [op4_coe (hw i) (toL4 hf), h2] with ω a b
      rw [a]
      refine integral_congr_ae ?_
      filter_upwards [b] with y hy
      rw [hy]
    filter_upwards [ae_all_iff.2 h7] with ω hω
    exact Finset.prod_congr rfl fun i _ => (hω i).symm
  · have h4 := hperm p132 (A ∩ ZZ 2) (hA.inter (ZZ_ms 2))
    have h5 : (fun x : W4 => fun i => x (p132 i)) ⁻¹' (A ∩ ZZ 2) = ((fun x : W4 => fun i => x (p132 i)) ⁻¹' A) ∩ ZZ 1 := by
      ext x; exact and_congr Iff.rfl (and_congr (hR _ x) Iff.rfl)
    rw [← h4, h5, hZ _ (hp _ hA)]
    congr 3
    ext p
    have : (fun i => qZ p (p132 i)) = ![p.1, p.2, -p.1, -p.2] := by funext i; fin_cases i <;> rfl
    simp only [Set.mem_preimage, Set.mem_setOf_eq, this]
  · have h4 := hperm p1423.symm (A ∩ ZZ 3) (hA.inter (ZZ_ms 3))
    have h5 : (fun x : W4 => fun i => x (p1423.symm i)) ⁻¹' (A ∩ ZZ 3) = ((fun x : W4 => fun i => x (p1423.symm i)) ⁻¹' A) ∩ ZZ 1 := by
      ext x; exact and_congr Iff.rfl (and_congr (hR _ x) Iff.rfl)
    rw [← h4, h5, hZ _ (hp _ hA)]
    congr 3
    ext p
    have : (fun i => qZ p (p1423.symm i)) = ![p.1, p.2, -p.2, -p.1] := by funext i; fin_cases i <;> rfl
    simp only [Set.mem_preimage, Set.mem_setOf_eq, this]

/-- **Lemma 3.1.** -/
theorem lemma_3_1 (hf : MemLp f 4 P) (hs : SharpField P f) {F : Measure ℂ} (hF : IsSpectral P f F) :
    ∃ (m : Measure W4) (h : W4 → ℂ), IsTau P f F m h := by
  obtain ⟨-, m, h, h1, -⟩ := exists_isTau hf hs
  exact ⟨m, h, by rwa [hF.unique (isSpectral_specF hf)]⟩

/-- `τ` is unique -/
theorem IsTau.unique {F F' : Measure ℂ} {m m' : Measure W4} {h h' : W4 → ℂ} (H : IsTau P f F m h) (H' : IsTau P f F' m' h') {A : Set W4} (hA : MeasurableSet A) :
    ∫ x in A, h x ∂m = ∫ x in A, h' x ∂m' := by
  have := H.finite
  have := H'.finite
  have key : ∀ {F : Measure ℂ} {m : Measure W4} {h : W4 → ℂ}, IsTau P f F m h → ∀ y : W4, ∫ x, gx L4 y x * h x ∂m = ∫ ω, ∏ i, (∫ z, (1 : ℂ) * f (z +ᵥ ω) ∂(Measure.dirac (y i))) ∂P := by
    intro F m h H y
    rw [H.a (fun i => Measure.dirac (y i)) (fun i => inferInstance) (fun _ _ => 1) fun i => integrable_const _]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ft, one_mul, integral_dirac, ← Complex.exp_sum]
    rw [gx, L4_apply]; push_cast; rw [Finset.sum_mul]
  have h1 := cm_uniq H.int H'.int (fun y => by rw [key H, key H']) (ind_bm hA)
  have h2 : ∀ (m : Measure W4) (h : W4 → ℂ), ∫ x, A.indicator (fun _ => (1 : ℂ)) x * h x ∂m = ∫ x in A, h x ∂m := by
    intro m h
    rw [← integral_indicator hA]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h : x ∈ A <;> simp [h]
  rwa [h2, h2] at h1

/-- **Lemma 3.2 (a)** -/
theorem lemma_3_2_a (hf : MemLp f 4 P) (hs : SharpField P f) :
    ∀ᵐ ω ∂P, HasSum (fun u : StarI => (M3 (starSet u) (ampl (toL4 hf) ω)).re) (∫ ω, f ω ^ 3 ∂P) := by
  filter_upwards [field_starBound hf hs] with ω h
  exact h.2.sum3

/-- **Lemma 3.2 (b)** -/
theorem lemma_3_2_b (hf : MemLp f 4 P) (hs : SharpField P f) {F : Measure ℂ} (hF : IsSpectral P f F) :
    ∀ᵐ ω ∂P, (∫ ω, f ω ^ 2 ∂P) ^ 2 - ∑' u : StarI, M2 (starSet u) (ampl (toL4 hf) ω) ^ 2 = (F.prod F).real {p | Mix p} := by
  filter_upwards [ae_isAmp (toL4 hf)] with ω h
  rw [hF.unique (isSpectral_specF hf), ← m2_eq hf]
  exact lemma_3_2_b' ((sharp_iff hf).1 hs) h

/-- **Lemma 3.2 (c)** -/
theorem lemma_3_2_c (hf : MemLp f 4 P) (hs : SharpField P f) {F : Measure ℂ} {m : Measure W4} {h : W4 → ℂ} (H : IsTau P f F m h) :
    ∀ᵐ ω ∂P, HasSum (fun u : StarI => M4 (starSet u) (ampl (toL4 hf) ω)) (∫ x in Del4, h x ∂m) := by
  obtain ⟨S, m', h', H', h1⟩ := exists_isTau hf hs
  filter_upwards [ae_isAmp (toL4 hf)] with ω hω
  rw [H.unique H' Del4_ms, ← h1 _ Del4_ms]
  exact lemma_3_2_c' (toL4_real hf) ((sharp_iff hf).1 hs) S hω

/-- the certificate principle for a field -/
theorem ACert.field {κ : ℝ} {w : ℂ → ℂ → ℂ → ℂ → ℝ} (hw : ACert κ w) (hf : MemLp f 4 P) (hs : SharpField P f) :
    ∀ᵐ ω ∂P, Summable (fun u : StarI => (M4 (starSet u) (ampl (toL4 hf) ω)).re) ∧
      ∑' u : StarI, (M4 (starSet u) (ampl (toL4 hf) ω)).re
        + κ * ((∫ ω, f ω ^ 2 ∂P) ^ 2 - ∑' u : StarI, M2 (starSet u) (ampl (toL4 hf) ω) ^ 2) ≤ ∫ ω, f ω ^ 4 ∂P := by
  have hr := toL4_real hf
  have hK := (sharp_iff hf).1 hs
  obtain ⟨S⟩ := exists_dec hr hK
  have h1 := hw.principle hr hK S
  have h2 : (tau S Set.univ).re = ∫ ω, f ω ^ 4 ∂P := by
    have h3 := Quad_prod hr S 0
    have h4 : (Set.univ.indicator fun _ => (1 : ℂ)) = gx L4 (0 : W4) := by
      funext x; rw [Set.indicator_of_mem (Set.mem_univ x), gx, map_zero]; simp
    rw [tau, h4, h3]
    have h5 : ∫ ω, ∏ i, (R4 P).U ((0 : W4) i) (toL4 hf) ω ∂P = ((∫ ω, f ω ^ 4 ∂P : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [toL4_coe hf] with ω h6
      simp only [Pi.zero_apply, (R4 P).zero', h6, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    rw [h5, ofReal_re]
  filter_upwards [ae_isAmp (toL4 hf)] with ω hω
  have h3 := (Complex.hasSum_iff _ _).1 (lemma_3_2_c' hr hK S hω) |>.1
  refine ⟨h3.summable, ?_⟩
  rw [h3.tsum_eq, ← m2_eq hf, lemma_3_2_b' hK hω, ← h2]
  exact h1

/-- **Theorem 4.1**, the inequality between stars, for every ergodic field with `Lφ = 0`. -/
theorem theorem_4_1 (hf : MemLp f 4 P) (hs : SharpField P f) :
    ∀ᵐ ω ∂P, Summable (fun u : StarI => (M4 (starSet u) (ampl (toL4 hf) ω)).re) ∧
      ∑' u : StarI, (M4 (starSet u) (ampl (toL4 hf) ω)).re
        + 17 / 20 * ((∫ ω, f ω ^ 2 ∂P) ^ 2 - ∑' u : StarI, M2 (starSet u) (ampl (toL4 hf) ω) ^ 2) ≤ ∫ ω, f ω ^ 4 ∂P :=
  vv_cert.field hf hs
end
end Dodecagonal
