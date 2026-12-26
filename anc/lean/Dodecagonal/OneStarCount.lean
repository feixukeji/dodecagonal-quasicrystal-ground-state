import Dodecagonal.OneStarCheck

/-! The numbers of resonant triples (192) and quadruples (3384) in `D`. -/

namespace Dodecagonal.OneStar
open Checker

theorem length_m3Terms : (m3Terms 1).length = 192 := by decide +kernel
theorem length_m4Terms : (m4Terms 1).length = 3384 := by decide +kernel

end Dodecagonal.OneStar
