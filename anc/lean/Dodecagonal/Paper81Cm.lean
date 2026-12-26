import Dodecagonal.CVal1
import Dodecagonal.CVal2

/-! # The expansion of `g_1q` in the basis `T_n(u/2q)`, `2q T_n(u/2q)` -/

namespace Dodecagonal
open Polynomial ZP
set_option maxRecDepth 100000

namespace Raw
/-- `g_1q(1 + r + 2v) = ∑ c_n Q_n(v)`: even part in `v²`, odd part `v ·` in `v²` -/
def G1q (R : Raw) : List Z3 := padd (psmul (2, 0) R.gS) (psmul (-1, 0) R.hD)
def ckcm (R : Raw) : Bool :=
  peq (pcomp (3, 1) (2, 0) R.G1q)
    (padd (two [(-2, 0), (0, 0), (8, -4)] [(-1, 0)] (evs R.cm) [(1, 0)] [(-1, 0), (0, 0), (4, -2)])
      (two [(-2, 0), (0, 0), (8, -4)] [(-1, 0)] (ods R.cm) [(0, 0), (2, 0)] [(0, 0), (-6, 0), (0, 0), (16, -8)]))
end Raw
lemma CData1.vcm : CData1.raw.ckcm = true := by decide +kernel
lemma CData2.vcm : CData2.raw.ckcm = true := by decide +kernel
end Dodecagonal
