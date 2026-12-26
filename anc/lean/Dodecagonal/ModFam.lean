import Dodecagonal.ModAlg
import Dodecagonal.Split2

/-! # Families of smooth fields with uniform bounds, modulo families that are small in mean square -/

universe u v

namespace Dodecagonal
open MeasureTheory Filter Topology Complex OneStar

/-- a probability space with a measure preserving action of the plane -/
structure Sys : Type (u + 1) where
  Ω : Type u
  [i1 : MeasurableSpace Ω]
  [i2 : AddAction ℂ Ω]
  [i3 : MeasurableVAdd₂ ℂ Ω]
  P : Measure Ω
  [i4 : IsProbabilityMeasure P]
  [i5 : VAddInvariantMeasure ℂ Ω P]
attribute [instance] Sys.i1 Sys.i2 Sys.i3 Sys.i4 Sys.i5

/-- families of smooth fields -/
abbrev Fam {ι : Type v} (s : ι → Sys.{u}) := ∀ i, smAlg (s i).Ω

namespace Fam
variable {ι : Type v} {s : ι → Sys.{u}}

/-- derivatives of families -/
noncomputable def dd (a b : ℂ) (F : Fam s) : Fam s := fun i => derL a b (F i)
lemma dd_add (a b : ℂ) (F G : Fam s) : dd a b (F + G) = dd a b F + dd a b G := by funext i; exact map_add _ _ _
lemma dd_mul (a b : ℂ) (F G : Fam s) : dd a b (F * G) = F * dd a b G + G * dd a b F := by
  funext i; exact (derL a b).leibniz (F i) (G i)
noncomputable abbrev dZ (F : Fam s) : Fam s := dd (-I) 1 F
noncomputable abbrev dW (F : Fam s) : Fam s := dd (-I) (-1) F

/-- the property holds for all derivatives up to order `n` -/
def Cl (p : Fam s → Prop) : ℕ → Fam s → Prop
  | 0, F => p F
  | n + 1, F => p F ∧ Cl p n (dZ F) ∧ Cl p n (dW F)

lemma Cl.zero {p : Fam s → Prop} : ∀ {n : ℕ} {F : Fam s}, Cl p n F → p F
  | 0, _, h => h
  | _ + 1, _, h => h.1
lemma Cl.pred {p : Fam s → Prop} : ∀ {n : ℕ} {F : Fam s}, Cl p (n + 1) F → Cl p n F
  | 0, _, h => h.1
  | _ + 1, _, h => ⟨h.1, h.2.1.pred, h.2.2.pred⟩
lemma Cl.add {p : Fam s → Prop} (hp : ∀ F G, p F → p G → p (F + G)) : ∀ {n : ℕ} {F G : Fam s}, Cl p n F → Cl p n G → Cl p n (F + G)
  | 0, _, _, h, h' => hp _ _ h h'
  | n + 1, F, G, h, h' => ⟨hp _ _ h.1 h'.1, by rw [dZ, dd_add]; exact h.2.1.add hp h'.2.1, by rw [dW, dd_add]; exact h.2.2.add hp h'.2.2⟩
lemma Cl.mul {p p' p'' : Fam s → Prop} (hm : ∀ F G, p F → p' G → p'' (F * G)) (ha : ∀ F G, p'' F → p'' G → p'' (F + G)) :
    ∀ {n : ℕ} {F G : Fam s}, Cl p n F → Cl p' n G → Cl p'' n (F * G)
  | 0, _, _, h, h' => hm _ _ h h'
  | n + 1, F, G, h, h' => by
    refine ⟨hm _ _ h.1 h'.1, ?_, ?_⟩
    · rw [dZ, dd_mul, mul_comm G]
      exact (h.pred.mul hm ha h'.2.1).add ha (h.2.1.mul hm ha h'.pred)
    · rw [dW, dd_mul, mul_comm G]
      exact (h.pred.mul hm ha h'.2.2).add ha (h.2.2.mul hm ha h'.pred)

/-- uniformly bounded -/
def Bdd (F : Fam s) : Prop := ∃ C : ℝ, ∀ i ω, ‖(F i).1 ω‖ ≤ C
/-- small in mean square, relative to `x` -/
def Sml (x : ι → ℝ) (F : Fam s) : Prop := ∃ K : ℝ, ∀ i, n2 (s i).P (F i) ≤ K * x i

lemma Bdd.add (F G : Fam s) (h : Bdd F) (h' : Bdd G) : Bdd (F + G) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  exact ⟨C + C', fun i ω => (norm_add_le _ _).trans (add_le_add (hC i ω) (hC' i ω))⟩
lemma Bdd.mul (F G : Fam s) (h : Bdd F) (h' : Bdd G) : Bdd (F * G) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C * C', fun i ω => ?_⟩
  change ‖(F i).1 ω * (G i).1 ω‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (hC i ω) (hC' i ω) (norm_nonneg _) ((norm_nonneg _).trans (hC i ω))

lemma n2_add {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [VAddInvariantMeasure ℂ Ω P] (f g : smAlg Ω) : n2 P (f + g) ≤ n2 P f + n2 P g := by
  rw [n2_cl, n2_cl, n2_cl, map_add]; exact norm_add_le _ _
lemma n2_mul_le {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [VAddInvariantMeasure ℂ Ω P] (f g : smAlg Ω) {C : ℝ} (hf : ∀ ω, ‖f.1 ω‖ ≤ C) : n2 P (f * g) ≤ C * n2 P g := by
  have hC : 0 ≤ C := by
    obtain ⟨ω⟩ := (inferInstance : NeZero P).out |> fun h => (nonempty_of_measure_ne_zero (μ := P) (s := Set.univ) (by simp)).to_type
    exact (norm_nonneg _).trans (hf ω)
  rw [n2_cl, n2_cl]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [cl_coe (P := P) (f * g), cl_coe (P := P) g] with ω h1 h2
  rw [h1, h2]
  change ‖f.1 ω * g.1 ω‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hf ω) (norm_nonneg _)

lemma Sml.add {x : ι → ℝ} (F G : Fam s) (h : Sml x F) (h' : Sml x G) : Sml x (F + G) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  exact ⟨C + C', fun i => (n2_add _ _ _).trans (by rw [add_mul]; exact add_le_add (hC i) (hC' i))⟩
lemma Sml.mul {x : ι → ℝ} (F G : Fam s) (h : Bdd F) (h' : Sml x G) : Sml x (F * G) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨|C| * C', fun i => (n2_mul_le _ _ _ fun ω => (hC i ω).trans (le_abs_self C)).trans ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC' i) (abs_nonneg _)

/-- constants depending on the index -/
noncomputable def cst (s : ι → Sys.{u}) (c : ι → ℂ) : Fam s := fun i => algebraMap ℂ _ (c i)
lemma dd_cst (a b : ℂ) (c : ι → ℂ) : dd a b (cst s c) = 0 := by funext i; exact (derL a b).map_algebraMap (c i)

lemma Cl.of_zero {p : Fam s → Prop} (h : p 0) : ∀ n, Cl p n 0
  | 0 => h
  | n + 1 => by
    have : ∀ a b, dd a b (0 : Fam s) = 0 := fun a b => by funext i; exact map_zero _
    exact ⟨h, by rw [dZ, this]; exact of_zero h n, by rw [dW, this]; exact of_zero h n⟩
lemma Bdd.zero : Bdd (0 : Fam s) := ⟨0, fun i ω => by change ‖(0 : ℂ)‖ ≤ 0; simp⟩
lemma Sml.zero {x : ι → ℝ} : Sml x (0 : Fam s) := ⟨0, fun i => by rw [n2_cl]; change ‖cl (s i).P 0‖ ≤ _; rw [map_zero]; simp⟩
lemma Cl.of_cst {c : ι → ℂ} {B : ℝ} (hc : ∀ i, ‖c i‖ ≤ B) : ∀ n, Cl Bdd n (cst s c)
  | 0 => ⟨B, fun i _ => hc i⟩
  | n + 1 => ⟨⟨B, fun i _ => hc i⟩, by rw [dZ, dd_cst]; exact Cl.of_zero Bdd.zero n, by rw [dW, dd_cst]; exact Cl.of_zero Bdd.zero n⟩

variable (s) in
/-- the algebra of uniformly smooth families -/
noncomputable def UA : Subalgebra ℂ (Fam s) where
  carrier := {F | ∀ n, Cl Bdd n F}
  mul_mem' h h' n := (h n).mul Bdd.mul Bdd.add (h' n)
  add_mem' h h' n := (h n).add Bdd.add (h' n)
  algebraMap_mem' c n := Cl.of_cst (c := fun _ => c) (B := ‖c‖) (fun _ => le_rfl) n

lemma UA.dd_mem {F : Fam s} (h : F ∈ UA s) : dZ F ∈ UA s ∧ dW F ∈ UA s := ⟨fun n => (h (n + 1)).2.1, fun n => (h (n + 1)).2.2⟩
lemma UA.cst_mem {c : ι → ℂ} {B : ℝ} (hc : ∀ i, ‖c i‖ ≤ B) : cst s c ∈ UA s := Cl.of_cst hc

variable (s) in
/-- the algebra of uniformly smooth families, as a type -/
def UR : Type (max v u) := {F : Fam s // F ∈ UA s}
noncomputable instance : CommRing (UR s) := inferInstanceAs (CommRing (UA s))
noncomputable instance : Algebra ℂ (UR s) := inferInstanceAs (Algebra ℂ (UA s))

variable (s) in
/-- the ideal of the families that are small in mean square -/
noncomputable def SI (x : ι → ℝ) : Ideal (UR s) where
  carrier := {F | ∀ n, Cl (Sml x) n F.1}
  add_mem' h h' n := (h n).add Sml.add (h' n)
  zero_mem' := Cl.of_zero Sml.zero
  smul_mem' F _ h' n := (F.2 n).mul Sml.mul Sml.add (h' n)

/-- the derivations of `UA` -/
noncomputable def uZ (F : UR s) : UR s := ⟨dZ F.1, (UA.dd_mem F.2).1⟩
noncomputable def uW (F : UR s) : UR s := ⟨dW F.1, (UA.dd_mem F.2).2⟩
lemma uZ_mem {x : ι → ℝ} {F : UR s} (h : F ∈ SI s x) : uZ F ∈ SI s x := fun n => (h (n + 1)).2.1
lemma uW_mem {x : ι → ℝ} {F : UR s} (h : F ∈ SI s x) : uW F ∈ SI s x := fun n => (h (n + 1)).2.2
lemma uZ_add (F G : UR s) : uZ (F + G) = uZ F + uZ G := Subtype.ext (dd_add _ _ _ _)
lemma uW_add (F G : UR s) : uW (F + G) = uW F + uW G := Subtype.ext (dd_add _ _ _ _)
lemma uZ_mul (F G : UR s) : uZ (F * G) = F * uZ G + G * uZ F := Subtype.ext (dd_mul _ _ _ _)
lemma uW_mul (F G : UR s) : uW (F * G) = F * uW G + G * uW F := Subtype.ext (dd_mul _ _ _ _)

/-- the quotient ring -/
def QR (s : ι → Sys.{u}) (x : ι → ℝ) : Type (max v u) := UR s ⧸ SI s x
noncomputable instance (s : ι → Sys.{u}) (x : ι → ℝ) : CommRing (QR s x) := inferInstanceAs (CommRing (UR s ⧸ SI s x))
noncomputable instance (s : ι → Sys.{u}) (x : ι → ℝ) : Algebra ℂ (QR s x) := inferInstanceAs (Algebra ℂ (UR s ⧸ SI s x))
variable {x : ι → ℝ}
noncomputable def qk (x : ι → ℝ) : UR s →ₐ[ℂ] QR s x := Ideal.Quotient.mkₐ ℂ (SI s x)
lemma qk_eq {F G : UR s} : qk x F = qk x G ↔ F - G ∈ SI s x := Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _
lemma qk_surj : Function.Surjective (qk (s := s) x) := Ideal.Quotient.mkₐ_surjective ℂ _

noncomputable def qZ' (y : QR s x) : QR s x := qk x (uZ (qk_surj (s := s) y).choose)
noncomputable def qW' (y : QR s x) : QR s x := qk x (uW (qk_surj (s := s) y).choose)
lemma qZ_mk (F : UR s) : qZ' (qk x F) = qk x (uZ F) := by
  rw [qZ', qk_eq]
  have h := qk_eq.1 (qk_surj (qk x F)).choose_spec
  have := uZ_mem h
  rwa [sub_eq_add_neg, uZ_add, show uZ (-F) = -uZ F from Subtype.ext (funext fun i => map_neg _ _), ← sub_eq_add_neg] at this
lemma qW_mk (F : UR s) : qW' (qk x F) = qk x (uW F) := by
  rw [qW', qk_eq]
  have h := qk_eq.1 (qk_surj (qk x F)).choose_spec
  have := uW_mem h
  rwa [sub_eq_add_neg, uW_add, show uW (-F) = -uW F from Subtype.ext (funext fun i => map_neg _ _), ← sub_eq_add_neg] at this

lemma chLap {U : Fin 24 → UR s} (h : ∀ i, uZ (uW (U i)) - algebraMap ℂ _ ((‖Dc i‖ ^ 2 : ℝ) : ℂ) * U i ∈ SI s x) :
    ChLap (R := QR s x) qZ' qW' fun i => qk x (U i) where
  Z_add y z := by
    obtain ⟨y, rfl⟩ := qk_surj y
    obtain ⟨z, rfl⟩ := qk_surj z
    rw [← map_add, qZ_mk, qZ_mk, qZ_mk, uZ_add, map_add]
  Z_mul y z := by
    obtain ⟨y, rfl⟩ := qk_surj y
    obtain ⟨z, rfl⟩ := qk_surj z
    rw [← map_mul, qZ_mk, qZ_mk, qZ_mk, uZ_mul, map_add, map_mul, map_mul]
  W_mul y z := by
    obtain ⟨y, rfl⟩ := qk_surj y
    obtain ⟨z, rfl⟩ := qk_surj z
    rw [← map_mul, qW_mk, qW_mk, qW_mk, uW_mul, map_add, map_mul, map_mul]
  lap i := by
    rw [qW_mk, qZ_mk, qk_eq.2 (h i), map_mul]
    rfl

/-! ### Band-limited families -/

lemma Cl.of_rp {m : Cut0} (x : ι → ℝ) : ∀ (n : ℕ) {F : Fam s}, (∀ i, Rp m (F i)) → Sml x F → Cl (Sml x) n F
  | 0, _, _, h => h
  | n + 1, F, hr, h => by
    have key : ∀ a b, (∀ i, Rp m (dd a b F i)) ∧ Sml x (dd a b F) := by
      intro a b
      refine ⟨fun i => (hr i).derL a b, ?_⟩
      obtain ⟨K, hK⟩ := h
      refine ⟨(∫ y, ‖dK a b m.kr y‖) * K, fun i => ?_⟩
      obtain ⟨B, hB⟩ := smAlg.bm (F i)
      have e : dd a b F i = cvs (dK a b m.kr) hB := by change derL a b (F i) = _; conv_lhs => rw [(hr i).eq hB, derL_cv]
      rw [e, mul_assoc]
      exact (n2_cv_le _ hB).trans (mul_le_mul_of_nonneg_left (hK i) (integral_nonneg fun _ => norm_nonneg _))
    exact ⟨h, Cl.of_rp x n (key _ _).1 (key _ _).2, Cl.of_rp x n (key _ _).1 (key _ _).2⟩

lemma UA.of_rp {m : Cut0} : ∀ (n : ℕ) {F : Fam s}, (∀ i, Rp m (F i)) → Bdd F → Cl Bdd n F
  | 0, _, _, h => h
  | n + 1, F, hr, h => by
    have key : ∀ a b, (∀ i, Rp m (dd a b F i)) ∧ Bdd (dd a b F) := by
      intro a b
      refine ⟨fun i => (hr i).derL a b, ?_⟩
      obtain ⟨K, hK⟩ := h
      refine ⟨K * ∫ y, ‖dK a b m.kr y‖, fun i ω => ?_⟩
      have hB : Bm K (F i).1 := ⟨(F i).2.meas, hK i⟩
      have e : dd a b F i = cvs (dK a b m.kr) hB := by change derL a b (F i) = _; conv_lhs => rw [(hr i).eq hB, derL_cv]
      rw [e]
      exact cv_norm_le _ hB ω
    exact ⟨h, UA.of_rp n (key _ _).1 (key _ _).2, UA.of_rp n (key _ _).1 (key _ _).2⟩
end Fam
end Dodecagonal
