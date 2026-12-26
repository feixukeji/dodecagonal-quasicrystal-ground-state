import Dodecagonal.Paper81Lim

/-! # Passing to the limit in `Σ_t`, `P_t` and the shell defects -/

universe u

namespace Dodecagonal
open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap ENNReal InnerProductSpace
open Rep

namespace P81
section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction ℂ Ω] [MeasurableVAdd₂ ℂ Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P]
variable {ψ : Lp ℂ 4 P} {g : ℕ → Lp ℂ 4 P} {a b : ℕ → smAlg Ω}

/-- the two components of a field -/
noncomputable def pA (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (ψ : Lp ℂ 4 P) : Lp ℂ 4 P := oP P zet1.kr ψ
noncomputable def pB (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (ψ : Lp ℂ 4 P) : Lp ℂ 4 P := oP P zetr.kr ψ

lemma zu_tendsto (κ : 𝓢(ℂ, ℂ)) (ρ : ℝ) (m : ℕ) (h : Tendsto g atTop (𝓝 ψ)) : Tendsto (fun n => Zu P ρ m (oP P κ (g n))) atTop (𝓝 (Zu P ρ m (oP P κ ψ))) := by
  refine Tendsto.const_smul (tendsto_finsetSum _ fun j _ => Tendsto.const_smul (mul4_tendsto ?_ ?_) _) _
  · obtain ⟨κ', e⟩ := oP_iter (P := P) κ (m - j); simp only [e]; exact oP_tendsto κ' h
  · obtain ⟨κ', e⟩ := oP_iter (P := P) κ j; simp only [e]; exact oP_tendsto κ' h
lemma D_tendsto (κ : 𝓢(ℂ, ℂ)) (v : ℂ) (h : Tendsto g atTop (𝓝 ψ)) : Tendsto (fun n => (R4 P).D v (oP P κ (g n))) atTop (𝓝 ((R4 P).D v (oP P κ ψ))) := by
  simp only [oP_D]; exact oP_tendsto _ h
lemma shl_tendsto (κ : 𝓢(ℂ, ℂ)) (ρ : ℝ) (h : Tendsto g atTop (𝓝 ψ)) : Tendsto (fun n => Shl P ρ (oP P κ (g n))) atTop (𝓝 (Shl P ρ (oP P κ ψ))) := by
  simp only [Shl, oP_D]
  exact ((oP_tendsto _ h).add (oP_tendsto _ h)).neg.sub ((oP_tendsto _ h).const_smul _)
lemma bb_tendsto {A B : ℕ → Lp ℂ 4 P} {A' B' : Lp ℂ 4 P} (h : Tendsto A atTop (𝓝 A')) (h' : Tendsto B atTop (𝓝 B')) (i : Fin 3) : Tendsto (fun n => BB P (A n) (B n) i) atTop (𝓝 (BB P A' B' i)) := by
  fin_cases i
  · exact mul4_tendsto h h
  · exact mul4_tendsto h' h'
  · exact (mul4_tendsto h h').const_smul _

theorem Seq.sigma (S : Seq ψ g a b) (D : Data) (t : ℝ) {χ₀ : ℝ → ℝ} (hχ : Chi χ₀) (X1 Xq : Fin 3 → Polynomial ℝ) :
    Tendsto (fun n => SigS P D t χ₀ X1 Xq (a n) (b n)) atTop (𝓝 (Sigma P D t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) (pA P ψ) (pB P ψ))) := by
  have e : (fun n => SigS P D t χ₀ X1 Xq (a n) (b n)) = fun n => Sigma P D t χ₀ (fun τ i => (X1 i).eval τ) (fun τ i => (Xq i).eval τ) (pA P (g n)) (pB P (g n)) :=
    funext fun n => ((S.la n).sigma (S.lb n) D t χ₀ X1 Xq).symm
  rw [e]
  have h1 : Tendsto (fun n => pA P (g n)) atTop (𝓝 (pA P ψ)) := oP_tendsto _ S.lim
  have h2 : Tendsto (fun n => pB P (g n)) atTop (𝓝 (pB P ψ)) := oP_tendsto _ S.lim
  refine SigV_tendsto t hχ (fun i => Lb.of_cont (X1 i).continuous) (fun i => Lb.of_cont (Xq i).continuous) (((incl P).continuous.tendsto _).comp h1) (((incl P).continuous.tendsto _).comp h2) ?_ (bb_tendsto h1 h2) ?_ ?_ ?_
  · exact (mul4_tendsto (D_tendsto _ _ S.lim) (D_tendsto _ _ S.lim)).sub (mul4_tendsto (D_tendsto _ _ S.lim) (D_tendsto _ _ S.lim))
  · intro m hm i
    have he : Even m := (Finset.mem_filter.1 hm).2.2
    fin_cases i
    · refine mult_tendsto hχ.lb (zu_tendsto _ 1 m S.lim) fun n => ?_
      have h3 : Zu P 1 m (pA P (g n)) = _ := (S.la n).zu (ρ := 1) (s := 1) (by norm_num) he
      change (R2 P).Con (Zu P 1 m (pA P (g n))) Bal
      rw [h3]; exact con_act_same (S.n2 n) false _
    · refine mult_tendsto hχ.lb (zu_tendsto _ q m S.lim) fun n => ?_
      have h3 : Zu P q m (pB P (g n)) = _ := (S.lb n).zu (ρ := q) (s := 1 / rr) (by rw [q2r]) he
      change (R2 P).Con (Zu P q m (pB P (g n))) Bal
      rw [h3]; exact con_act_same (S.n2 n) true _
  · intro n i
    have : BB P (pA P (g n)) (pB P (g n)) = VB P (a n) (b n) := (S.la n).bb (S.lb n)
    rw [this]; exact con_VB (S.n2 n) i
  · intro n
    have : JJ P (pA P (g n)) (pB P (g n)) = VJ P (a n) (b n) := (S.la n).jj (S.lb n)
    rw [this]; exact con_VJ (S.n2 n)

lemma ptF_eq (t : ℝ) {C : Lp ℂ 4 P} {c : smAlg Ω} (h : LS C c) (hc : cj c = c) : PtF P t C = Pt P t c := by
  have hcc : cj (c * c) = c * c := by rw [cj_mul, hc]
  have h2 : ∀ {f : smAlg Ω}, cj f = f → ((fieldTr P).tr (f * f)).re = ‖cl P f‖ ^ 2 := fun {f} hf => by
    have := inner_cl (P := P) f f
    rw [hf] at this
    change (meanL P (f * f)).re = _
    rw [← this, inner_self_eq_norm_sq_to_K]; norm_cast
  have h3 : ⟪cl P c, cl P (c * c)⟫_ℂ = (fieldTr P).tr (c * c * c) := by rw [inner_cl, hc, ← mul_assoc]; rfl
  rw [PtF, Pt, h.mul h, h.incl, h3, h2 hc, ← h2 hcc, ← mul_assoc]
lemma ptF_tendsto (t : ℝ) {C : ℕ → Lp ℂ 4 P} {C' : Lp ℂ 4 P} (h : Tendsto C atTop (𝓝 C')) : Tendsto (fun n => PtF P t (C n)) atTop (𝓝 (PtF P t C')) := by
  have h1 := mul4_tendsto h h
  have h2 : Tendsto (fun n => incl P (C n)) atTop (𝓝 (incl P C')) := ((incl P).continuous.tendsto _).comp h
  exact ((((h1.norm.pow 2).const_mul t).sub ((Complex.continuous_re.tendsto _).comp (h2.inner h1))).add ((h2.norm.pow 2).const_mul _)).add tendsto_const_nhds
theorem Seq.pt (S : Seq ψ g a b) (t : ℝ) : Tendsto (fun n => Pt P t (a n + b n)) atTop (𝓝 (PtF P t (pA P ψ + pB P ψ))) := by
  have e : (fun n => Pt P t (a n + b n)) = fun n => PtF P t (pA P (g n) + pB P (g n)) := funext fun n => by
    have h := (S.la n).comb (S.lb n) 1 1
    simp only [one_smul] at h
    exact (ptF_eq t h (by rw [cj_add, (S.n2 n).ra, (S.n2 n).rb])).symm
  rw [e]
  exact ptF_tendsto t ((oP_tendsto _ S.lim).add (oP_tendsto _ S.lim))

lemma np_two (f : smAlg Ω) : np P 2 f = ‖cl P f‖ := by
  rw [np, cl, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
lemma np_four {F : Lp ℂ 4 P} {f : smAlg Ω} (h : LS F f) : np P 4 f = ‖F‖ := by
  rw [np, Lp.norm_def, eLpNorm_congr_ae h.ae]
lemma e2 : ENNReal.ofReal (1 / (1 / 2)) = 2 := by norm_num
lemma e4 : ENNReal.ofReal (1 / (1 / 4)) = 4 := by norm_num
lemma e6 : ENNReal.ofReal (1 / (1 / 6)) = 6 := by norm_num
theorem Seq.ed2 (S : Seq ψ g a b) : Tendsto (fun n => Ed P (1 / 2) (a n) (b n)) atTop (𝓝 (‖incl P (Shl P 1 (pA P ψ))‖ + ‖incl P (Shl P q (pB P ψ))‖)) := by
  have e : (fun n => Ed P (1 / 2) (a n) (b n)) = fun n => ‖incl P (Shl P 1 (pA P (g n)))‖ + ‖incl P (Shl P q (pB P (g n)))‖ := funext fun n => by
    have h1 := (S.la n).shl 1
    have h2 := (S.lb n).shl q
    rw [one_pow] at h1; rw [q2r] at h2
    rw [Ed, e2, np_two, np_two, ← h1.incl, ← h2.incl]; rfl
  rw [e]
  exact (((incl P).continuous.tendsto _).comp (shl_tendsto _ 1 S.lim)).norm.add (((incl P).continuous.tendsto _).comp (shl_tendsto _ q S.lim)).norm
theorem Seq.ed4 (S : Seq ψ g a b) : Tendsto (fun n => Ed P (1 / 4) (a n) (b n)) atTop (𝓝 (‖Shl P 1 (pA P ψ)‖ + ‖Shl P q (pB P ψ)‖)) := by
  have e : (fun n => Ed P (1 / 4) (a n) (b n)) = fun n => ‖Shl P 1 (pA P (g n))‖ + ‖Shl P q (pB P (g n))‖ := funext fun n => by
    have h1 := (S.la n).shl 1
    have h2 := (S.lb n).shl q
    rw [one_pow] at h1; rw [q2r] at h2
    rw [Ed, e4, np_four h1, np_four h2]; rfl
  rw [e]
  exact (shl_tendsto _ 1 S.lim).norm.add (shl_tendsto _ q S.lim).norm

/-- the constant of the two cut-offs -/
noncomputable def cK : ℝ := (∫⁻ y, ‖zet1.kr y‖ₑ).toReal + (∫⁻ y, ‖zetr.kr y‖ₑ).toReal
lemma cK_nonneg : 0 ≤ cK := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
theorem Seq.es4 (S : Seq ψ g a b) (n : ℕ) : Es P (1 / 4) (a n) (b n) ≤ cK * (eLpNorm (ψ : Ω → ℂ) 4 P).toReal := by
  obtain ⟨h1, h2⟩ := S.est n 4 (by norm_num) (by norm_num) (Lp.eLpNorm_ne_top ψ)
  rw [Es, e4, cK, add_mul]; exact add_le_add h1 h2
theorem Seq.es6 (S : Seq ψ g a b) (h : eLpNorm (ψ : Ω → ℂ) 6 P ≠ ∞) (n : ℕ) : Es P (1 / 6) (a n) (b n) ≤ cK * (eLpNorm (ψ : Ω → ℂ) 6 P).toReal := by
  obtain ⟨h1, h2⟩ := S.est n 6 (by norm_num) (by norm_num) h
  rw [Es, e6, cK, add_mul]; exact add_le_add h1 h2

/-! ### near-shell fields -/
/-- **near-shell fields** `ψ = ψ₁ + ψ_q`: real, in `L⁴`, with the spectrum of `ψ_ρ` in `A_ρ` -/
structure NearShell (P : Measure Ω) [IsProbabilityMeasure P] [VAddInvariantMeasure ℂ Ω P] (η : ℝ) (ψ a b : Lp ℂ 4 P) : Prop where
  real : star ψ = ψ
  sum : ψ = a + b
  ca : (R2 P).Con (incl P a) (Ash 1 η)
  cb : (R2 P).Con (incl P b) (Ash q η)

lemma ft_cut (m : Cut0) (f : Lp ℂ 2 P) : MemLp (Rep.ft volume m.kr) 2 ((R2 P).spec f) := by
  have e : Rep.ft volume m.kr = m.f := funext fun k => m.ft_kr k
  rw [e]; exact m.bmu.memLp _
lemma cut_keep {m : Cut0} {f : Lp ℂ 2 P} {s : Set ℂ} (h : (R2 P).Con f s) (hm : ∀ k ∈ s, m.f k = 1) : (R2 P).op volume m.kr f = f := by
  rw [(R2 P).op_eq_sp m.kr.integrable]
  conv_rhs => rw [← (R2 P).sp_one (f := f)]
  exact (R2 P).sp_congr (ft_cut m f) (Eventually.mono h fun k hk => by rw [m.ft_kr, hm k hk])
lemma cut_kill {m : Cut0} {f : Lp ℂ 2 P} {s : Set ℂ} (h : (R2 P).Con f s) (hm : ∀ k ∈ s, m.f k = 0) : (R2 P).op volume m.kr f = 0 := by
  rw [(R2 P).op_eq_sp m.kr.integrable]
  have h1 : (R2 P).sp f (Rep.ft volume m.kr) = (R2 P).sp f fun _ => 0 * 1 := (R2 P).sp_congr (ft_cut m f) (Eventually.mono h fun k hk => by rw [m.ft_kr, hm k hk, zero_mul])
  rw [h1, (R2 P).sp_smul (Bmu.memLp ⟨measurable_const, 1, fun _ => by simp⟩ _), zero_smul]
end
end P81
end Dodecagonal
