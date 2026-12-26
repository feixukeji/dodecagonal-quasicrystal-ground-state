import Dodecagonal.CVal1
import Dodecagonal.CVal2

/-! # Further kernel checks for the continuous certificates: condition (P2) and the kernel condition in (P4) -/

namespace Dodecagonal
open ZP
set_option maxRecDepth 100000
/-- the constant cut-off -/
def cutone : Cut := ⟨[(1, 0)], 1⟩

namespace Raw
/-- the entries of `G(z)` and its leading minors -/
def m2 (R : Raw) (z : Z3) : Z3 := zadd (zmul (pev z R.g1) (pev z R.gq)) (zneg (zmul (pev z R.hC) (pev z R.hC)))
def m3 (R : Raw) (z : Z3) : Z3 :=
  zadd (zmul (R.m2 z) (pev z R.gS)) (zneg (zadd (zmul (pev z R.g1) (zmul (pev z R.hB) (pev z R.hB))) (zadd (zmul (pev z R.gq) (zmul (pev z R.hA) (pev z R.hA)))
    (zmul (-2, 0) (zmul (pev z R.hC) (zmul (pev z R.hA) (pev z R.hB)))))))
def ckpd (R : Raw) (z : Z3) : Bool := zpos (pev z R.g1) && zpos (R.m2 z) && zpos (R.m3 z)
end Raw

namespace CData1
lemma p2 : zzero 20 cutone 1 20 0 g1 gq hC k1 kq km = true := by decide +kernel
lemma pd1 : raw.ckpd (1, 0) = true := by decide +kernel
lemma pdq : raw.ckpd (2, 1) = true := by decide +kernel
/-- **(P2)** for `t = 4/141` -/
theorem P2 {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 20) (x y : ℝ) (hK : 0 ≤ raw.KM.form τ x y 0) : raw.KM.form τ x y 0 ≤ raw.GM.form τ x y 0 := by
  have h := zzero_sound p2 h0 (by push_cast; linarith) x y (by exact hK)
  have e : (pv cutone.cl τ / (cutone.Lc : ℤ)) ^ 2 = 1 := by simp [cutone, pv_cons, pv_nil, ZP.ev_int]
  rw [e, one_mul, sub_nonneg] at h
  refine h.trans_eq ?_
  simp [Mat.form, Raw.GM, raw]
/-! the slightly larger ranges of (P1) in the paper -/
def M0 : Mat := ⟨[], [], [], [], [], []⟩
lemma e1 : zplain 20 cutone 867 868 1000 1 1 M012 M0 = true := by decide +kernel
lemma e2 : zplain 20 cutone 8596 8597 1000 1 1 M12 M0 = true := by decide +kernel
lemma e3 : zplain 20 cutone 149290 149293 10000 1 1 M1 M0 = true := by decide +kernel
lemma e4 : scal 867 868 1000 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma e5 : scal 8596 8597 1000 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
end CData1
namespace CData2
lemma p2 : zplain 31 cutone 0 1 20 1 1 M01 N01 = true := by decide +kernel
lemma pd1 : raw.ckpd (1, 0) = true := by decide +kernel
lemma pdq : raw.ckpd (2, 1) = true := by decide +kernel
/-- **(P2)** for `t = 22/705` -/
theorem P2 {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 20) (x y : ℝ) (hK : 0 ≤ raw.KM.form τ x y 0) : raw.KM.form τ x y 0 ≤ raw.GM.form τ x y 0 := by
  have h := zplain_sound p2 (τ := τ) (by push_cast; linarith) (by push_cast; linarith) x y 0 (by exact hK)
  have e : (pv cutone.cl τ / (cutone.Lc : ℤ)) ^ 2 = 1 := by simp [cutone, pv_cons, pv_nil, ZP.ev_int]
  rw [e, one_mul, sub_nonneg] at h
  refine h.trans_eq ?_
  simp [Mat.form, Raw.GM, raw, M01]
/-! the slightly larger ranges of (P1) in the paper -/
def M0 : Mat := ⟨[], [], [], [], [], []⟩
lemma e1 : zplain 31 cutone 867 868 1000 1 1 M012 M0 = true := by decide +kernel
lemma e2 : zplain 31 cutone 8596 8597 1000 1 1 M12 M0 = true := by decide +kernel
lemma e3 : zplain 31 cutone 149290 149293 10000 1 1 M1 M0 = true := by decide +kernel
lemma e4 : scal 867 868 1000 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
lemma e5 : scal 8596 8597 1000 (red4 (4, 1) (5, 2) dl).2 = true := by decide +kernel
end CData2
end Dodecagonal
