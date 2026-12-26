import Dodecagonal.OneStarCert4  -- only so that the two memory-hungry checks do not run at the same time

/-! Kernel check of the single-star certificate at `t = 5/141`. -/

namespace Dodecagonal.OneStar
open Checker

theorem blocksOK5 : blocksOK blocks5 = true := by decide +kernel
theorem identity5 : zeroSum 19 (allTerms N5 E5 5 blocks5 diffs5) = true := by decide +kernel

end Dodecagonal.OneStar
