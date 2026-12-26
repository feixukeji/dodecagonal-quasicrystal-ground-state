import Dodecagonal.CPos2
import Dodecagonal.CertR

/-! The checks for `t = 22/705`. -/

namespace Dodecagonal.CData2
open ZP
set_option maxRecDepth 100000
def raw : Raw := ⟨L, 22 * L / 235, hA, hB, hC, hD, g1, gq, gS, dl, k1, km, kq, c1, cq, cm, b1, bq, 12⟩
lemma vL : decide (0 < raw.L) = true := by decide +kernel
lemma vS : raw.ckS = true := by decide +kernel
lemma vC : raw.ckC = true := by decide +kernel
lemma vA : raw.ckA = true := by decide +kernel
lemma vB : raw.ckB = true := by decide +kernel
lemma v1 : raw.ck1 = true := by decide +kernel
lemma vq : raw.ckq = true := by decide +kernel
lemma vm : raw.ckm = true := by decide +kernel
lemma vK : raw.ckK = true := by decide +kernel
lemma vP : raw.ckP = true := by decide +kernel
lemma vw : raw.ckw = true := by decide +kernel
lemma vY : raw.ckY = true := by decide +kernel
theorem valid : raw.Valid := ⟨vL, vS, vC, vA, vB, v1, vq, vm, vK, vP, vw, vY, fun _ _ _ _ h0 hx hy hz hK => pos h0 hx hy hz hK, fun _ h h' => delta_nonneg h h'⟩
end Dodecagonal.CData2
