import Dodecagonal.OneStarCheck

/-! Kernel check of the single-star certificate at `t = 4/141`. -/

namespace Dodecagonal.OneStar
open Checker

theorem blocksOK4 : blocksOK blocks4 = true := by decide +kernel
theorem identity4 : zeroSum 19 (allTerms N4 E4 4 blocks4 diffs4) = true := by decide +kernel

end Dodecagonal.OneStar
