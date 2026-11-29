import Bounds.Frontier

namespace EditCodes.HighDistance
open Frontier Ternary

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem no_six_10_8 : possible 2 8 6 12 = false := by native_decide
theorem no_five_11_9 : possible 2 9 5 8 = false := by native_decide
theorem no_four_13_11 : possible 2 11 4 5 = false := by native_decide
theorem no_four_7_6 : possible 1 6 4 5 = false := by native_decide

theorem six_upper_10_8 (C : List Word) (h : IsCode 10 8 C) : C.length ≤ 6 :=
  upper_of_impossible (by decide) no_six_10_8 C h

theorem five_upper_11_9 (C : List Word) (h : IsCode 11 9 C) : C.length ≤ 5 :=
  upper_of_impossible (by decide) no_five_11_9 C h

theorem four_upper_13_11 (C : List Word) (h : IsCode 13 11 C) : C.length ≤ 4 :=
  upper_of_impossible (by decide) no_four_13_11 C h

theorem four_upper_7_6 (C : List Word) (h : IsCode 7 6 C) : C.length ≤ 4 :=
  upper_of_impossible (by decide) no_four_7_6 C h

end EditCodes.HighDistance
