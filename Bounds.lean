import Bounds.Column
import Bounds.Computation
import Bounds.Reduction
import Bounds.Witness
import EditCodes.Alignment

namespace EditCodes.HighDistance

theorem optimal_9_7 : OptimalSize (Fin 3) 9 7 7 :=
  ⟨lower_9_7, upper_9_7_of search_empty⟩

theorem optimal_10_9 : OptimalSize (Fin 3) 10 9 4 :=
  optimal_four (by decide) (by decide)

theorem upper_10_8 (C : List (List (Fin 3))) (h : IsCode 10 8 C) : C.length ≤ 7 := by
  have ht := puncture_code (n := 9) (d := 7) (by decide) h
  simpa using optimal_9_7.2 _ ht

end EditCodes.HighDistance

#print axioms EditCodes.HighDistance.optimal_9_7
#print axioms EditCodes.HighDistance.optimal_10_9
#print axioms EditCodes.HighDistance.optimal_four
#print axioms EditCodes.HighDistance.lower_10_8
#print axioms EditCodes.HighDistance.upper_10_8
