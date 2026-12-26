import Dodecagonal.CertMk
import Dodecagonal.PosSQ
import Dodecagonal.Basic
import Dodecagonal.Paper81Chk
import Dodecagonal.Paper81Cm

/-! # The remaining facts on the raw data -/

namespace Dodecagonal
open Polynomial Cir ZP

lemma q2r : q ^ 2 = rr := by rw [q_sq]; rfl

namespace Raw
variable {R : Raw}

/-- the additional checks -/
structure Valid2 (R : Raw) (bt gm : Z3) : Prop where
  cm : R.ckcm = true
  len : (decide (R.c1.length ≤ 24) && decide (R.cq.length ≤ 24) && decide (R.cm.length ≤ 24)) = true
  pd1 : R.ckpd (1, 0) = true
  pdq : R.ckpd (2, 1) = true
  bg : (zeq (row (1, 0) R.hA R.hB R.gS) (zneg bt) && zeq (row (2, 1) R.hA R.hB R.gS) (zneg gm)) = true
  pos : ∀ τ x y z : ℝ, 0 ≤ τ → (x ≠ 0 → τ ≤ 4001 / 1000) → (y ≠ 0 → τ ≤ 149293 / 10000) → (z ≠ 0 → 867 / 1000 ≤ τ ∧ τ ≤ 8597 / 1000) → 0 ≤ R.GM.form τ x y z
  posδ : ∀ τ : ℝ, 867 / 1000 ≤ τ → τ ≤ 8597 / 1000 → 0 ≤ pv R.dl τ
  p2 : ∀ τ x y : ℝ, 0 ≤ τ → τ ≤ 1 / 20 → 0 ≤ R.KM.form τ x y 0 → R.KM.form τ x y 0 ≤ R.GM.form τ x y 0

/-- the numerical bounds of the ranges -/
lemma q_bds : 3.863703 < 2 * q ∧ 2 * q < 3.863704 ∧ q ^ 2 = rr ∧ 3.7320508 < rr ∧ rr < 3.7320509 := by
  have h1 := rr_bds
  have h2 := q2r
  have h3 := q_pos
  refine ⟨?_, ?_, h2, h1.1, h1.2⟩ <;> nlinarith [h1.1, h1.2]

lemma KM_nonneg (v : R.Valid) (τ x y : ℝ) : 0 ≤ R.KM.form τ x y 0 := by
  have hK := (mkCert v)
  have k1 := (mkCert v).hk1
  have k2 := (mkCert v).hkm
  have k3 := (mkCert v).hkq
  have posK := (mkCert v).posK
  change P R.k1 = ∑ m ∈ Finset.range R.M, C (kf R.c1 m) * _ at k1
  change P R.km = ∑ m ∈ Finset.range R.M, C (kf R.cm m) * _ at k2
  change P R.kq = ∑ m ∈ Finset.range R.M, C (kf R.cq m) * _ at k3
  change ∀ m x y, 0 ≤ kf R.c1 m * x ^ 2 + 2 * kf R.cm m * (x * y) + kf R.cq m * y ^ 2 at posK
  have e1 : pv R.k1 τ = ∑ m ∈ Finset.range R.M, kf R.c1 m * ((1 - 1 / 4 * τ) * (1 - 1 / 4 * τ)) ^ m := by
    rw [pv, k1]; simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one]
  have e2 : pv R.km τ = ∑ m ∈ Finset.range R.M, kf R.cm m * ((1 - 1 / 4 * τ) * (1 - 1 / (4 * rr) * τ)) ^ m := by
    rw [pv, k2]; simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one]
  have e3 : pv R.kq τ = ∑ m ∈ Finset.range R.M, kf R.cq m * ((1 - 1 / (4 * rr) * τ) * (1 - 1 / (4 * rr) * τ)) ^ m := by
    rw [pv, k3]; simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one]
  simp only [KM, Mat.form, pv_nil, e1, e2, e3]
  have : 0 ≤ ∑ m ∈ Finset.range R.M, (kf R.c1 m * ((1 - 1 / 4 * τ) ^ m * x) ^ 2 + 2 * kf R.cm m * (((1 - 1 / 4 * τ) ^ m * x) * ((1 - 1 / (4 * rr) * τ) ^ m * y)) + kf R.cq m * ((1 - 1 / (4 * rr) * τ) ^ m * y) ^ 2) :=
    Finset.sum_nonneg fun m _ => posK m _ _
  refine this.trans_eq ?_
  have e4 := sum3 R.M (fun m => kf R.c1 m * ((1 - 1 / 4 * τ) * (1 - 1 / 4 * τ)) ^ m) (fun m => kf R.cq m * ((1 - 1 / (4 * rr) * τ) * (1 - 1 / (4 * rr) * τ)) ^ m)
    (fun m => kf R.cm m * ((1 - 1 / 4 * τ) * (1 - 1 / (4 * rr) * τ)) ^ m) x y
  have e6 : ∀ m ∈ Finset.range R.M, (kf R.c1 m * ((1 - 1 / 4 * τ) ^ m * x) ^ 2 + 2 * kf R.cm m * (((1 - 1 / 4 * τ) ^ m * x) * ((1 - 1 / (4 * rr) * τ) ^ m * y)) + kf R.cq m * ((1 - 1 / (4 * rr) * τ) ^ m * y) ^ 2)
    = kf R.c1 m * ((1 - 1 / 4 * τ) * (1 - 1 / 4 * τ)) ^ m * x ^ 2 + kf R.cq m * ((1 - 1 / (4 * rr) * τ) * (1 - 1 / (4 * rr) * τ)) ^ m * y ^ 2 + 2 * (kf R.cm m * ((1 - 1 / 4 * τ) * (1 - 1 / (4 * rr) * τ)) ^ m) * (x * y) := fun m _ => by
    generalize 1 - 1 / 4 * τ = u
    generalize 1 - 1 / (4 * rr) * τ = v
    rw [mul_pow u u, mul_pow v v, mul_pow u v]; ring
  rw [Finset.sum_congr rfl e6, ← e4]; ring
end Raw

namespace CData1
open Raw
lemma pos2 (τ x y z : ℝ) (h0 : 0 ≤ τ) (hx : x ≠ 0 → τ ≤ 4001 / 1000) (hy : y ≠ 0 → τ ≤ 149293 / 10000) (hz : z ≠ 0 → 867 / 1000 ≤ τ ∧ τ ≤ 8597 / 1000) : 0 ≤ raw.GM.form τ x y z := by
  have m0 : ∀ x y z : ℝ, M0.form τ x y z = 0 := fun x y z => by simp [Mat.form, M0, pv_nil]
  have hk := KM_nonneg valid τ
  by_cases a1 : 14929 / 1000 < τ
  · have x0 : x = 0 := by by_contra h; linarith [hx h]
    have z0 : z = 0 := by by_contra h; linarith [(hz h).2]
    subst x0 z0
    by_cases y0 : y = 0
    · subst y0; simp [Mat.form]
    · have h := zplain_sound e3 (τ := τ) (by push_cast; linarith) (by push_cast; linarith [hy y0]) y 0 0 (by rw [m0])
      rw [m0, mul_zero, sub_zero] at h
      refine h.trans_eq ?_
      simp [Mat.form, Raw.GM, raw, M1]
  · by_cases a2 : z ≠ 0 ∧ τ < 868 / 1000
    · have h := zplain_sound e1 (τ := τ) (by push_cast; linarith [(hz a2.1).1]) (by push_cast; linarith) x y z (by rw [m0])
      rw [m0, mul_zero, sub_zero] at h
      exact h
    · by_cases a3 : z ≠ 0 ∧ 8596 / 1000 < τ
      · have x0 : x = 0 := by by_contra h; linarith [hx h]
        subst x0
        have h := zplain_sound e2 (τ := τ) (by push_cast; linarith) (by push_cast; linarith [(hz a3.1).2]) y z 0 (by rw [m0])
        rw [m0, mul_zero, sub_zero] at h
        refine h.trans_eq ?_
        simp [Mat.form, Raw.GM, raw, M12]
      · have h := valid.pos τ x y z h0 hx (fun _ => not_lt.1 a1) (fun h => ⟨not_lt.1 fun h' => a2 ⟨h, h'⟩, not_lt.1 fun h' => a3 ⟨h, h'⟩⟩) hk
        have := mul_nonneg (sq_nonneg (pv cut.cl τ / cut.Lc)) (hk x y)
        linarith
lemma posd2 (τ : ℝ) (h0 : 867 / 1000 ≤ τ) (h1 : τ ≤ 8597 / 1000) : 0 ≤ pv raw.dl τ := by
  rcases le_total τ (868 / 1000) with h | h
  · exact red4_nonneg dr (scal_sound e4 (by push_cast; linarith) (by push_cast; linarith))
  rcases le_total τ (8596 / 1000) with h' | h'
  · exact delta_nonneg h h'
  · exact red4_nonneg dr (scal_sound e5 (by push_cast; linarith) (by push_cast; linarith))
theorem valid2 : raw.Valid2 beta gamma := ⟨vcm, by decide +kernel, pd1, pdq, by decide +kernel, pos2, posd2, fun _ x y h0 h1 h => P2 h0 h1 x y h⟩
end CData1

namespace CData2
open Raw
lemma pos2 (τ x y z : ℝ) (h0 : 0 ≤ τ) (hx : x ≠ 0 → τ ≤ 4001 / 1000) (hy : y ≠ 0 → τ ≤ 149293 / 10000) (hz : z ≠ 0 → 867 / 1000 ≤ τ ∧ τ ≤ 8597 / 1000) : 0 ≤ raw.GM.form τ x y z := by
  have m0 : ∀ x y z : ℝ, M0.form τ x y z = 0 := fun x y z => by simp [Mat.form, M0, pv_nil]
  have hk := KM_nonneg valid τ
  by_cases a1 : 14929 / 1000 < τ
  · have x0 : x = 0 := by by_contra h; linarith [hx h]
    have z0 : z = 0 := by by_contra h; linarith [(hz h).2]
    subst x0 z0
    by_cases y0 : y = 0
    · subst y0; simp [Mat.form]
    · have h := zplain_sound e3 (τ := τ) (by push_cast; linarith) (by push_cast; linarith [hy y0]) y 0 0 (by rw [m0])
      rw [m0, mul_zero, sub_zero] at h
      refine h.trans_eq ?_
      simp [Mat.form, Raw.GM, raw, M1]
  · by_cases a2 : z ≠ 0 ∧ τ < 868 / 1000
    · have h := zplain_sound e1 (τ := τ) (by push_cast; linarith [(hz a2.1).1]) (by push_cast; linarith) x y z (by rw [m0])
      rw [m0, mul_zero, sub_zero] at h
      exact h
    · by_cases a3 : z ≠ 0 ∧ 8596 / 1000 < τ
      · have x0 : x = 0 := by by_contra h; linarith [hx h]
        subst x0
        have h := zplain_sound e2 (τ := τ) (by push_cast; linarith) (by push_cast; linarith [(hz a3.1).2]) y z 0 (by rw [m0])
        rw [m0, mul_zero, sub_zero] at h
        refine h.trans_eq ?_
        simp [Mat.form, Raw.GM, raw, M12]
      · have h := valid.pos τ x y z h0 hx (fun _ => not_lt.1 a1) (fun h => ⟨not_lt.1 fun h' => a2 ⟨h, h'⟩, not_lt.1 fun h' => a3 ⟨h, h'⟩⟩) hk
        have := mul_nonneg (sq_nonneg (pv cut.cl τ / cut.Lc)) (hk x y)
        linarith
lemma posd2 (τ : ℝ) (h0 : 867 / 1000 ≤ τ) (h1 : τ ≤ 8597 / 1000) : 0 ≤ pv raw.dl τ := by
  rcases le_total τ (868 / 1000) with h | h
  · exact red4_nonneg dr (scal_sound e4 (by push_cast; linarith) (by push_cast; linarith))
  rcases le_total τ (8596 / 1000) with h' | h'
  · exact delta_nonneg h h'
  · exact red4_nonneg dr (scal_sound e5 (by push_cast; linarith) (by push_cast; linarith))
theorem valid2 : raw.Valid2 beta gamma := ⟨vcm, by decide +kernel, pd1, pdq, by decide +kernel, pos2, posd2, fun _ x y h0 h1 h => P2 h0 h1 x y h⟩
end CData2

end Dodecagonal
