import Bounds.Column
import Bounds.BoundaryCases
import Bounds.Characterization
import Bounds.Computation
import Bounds.Reduction
import Bounds.Witness
import EditCodes.Alignment

namespace EditCodes.HighDistance

theorem optimal_9_7 : OptimalSize (Fin 3) 9 7 7 :=
  ⟨lower_9_7, upper_9_7_of search_empty⟩

theorem optimal_10_9 : OptimalSize (Fin 3) 10 9 4 :=
  optimal_four (by decide) (by decide)

theorem optimal_10_8 : OptimalSize (Fin 3) 10 8 6 := ⟨lower_10_8, six_upper_10_8⟩

theorem upper_10_8 (C : List (List (Fin 3))) (h : IsCode 10 8 C) : C.length ≤ 6 :=
  optimal_10_8.2 C h

theorem optimal_11_9 : OptimalSize (Fin 3) 11 9 5 := by
  obtain ⟨C,h,sz,w,hw,lw⟩ := lower_12_10
  refine ⟨⟨C.map List.tail, puncture_code (by decide : 0 < 9) h, by simpa using sz,
    w.tail, List.mem_map.mpr ⟨w,hw,rfl⟩, by simp [List.length_tail,lw]⟩, five_upper_11_9⟩

theorem optimal_12_10 : OptimalSize (Fin 3) 12 10 5 :=
  ⟨lower_12_10, puncture_upper (by decide : 0 < 9) five_upper_11_9 1⟩

private theorem four_lower {n d : Nat} (hn : 0 < n) (hd : d ≤ n) :
    ∃ C : List (List (Fin 3)), IsCode n d C ∧ C.length = 4 ∧ ∃ w ∈ C, w.length = n := by
  obtain ⟨C,h,sz,lw⟩ := (optimal_four (Nat.le_refl n) (by simpa using hn)).1
  exact ⟨C,⟨h.nodup,h.bounded,h.separated.imp (fun hxy => Nat.le_trans hd hxy)⟩,sz,lw⟩

theorem diagonal_one_four (k : Nat) : OptimalSize (Fin 3) (7+k) (6+k) 4 :=
  ⟨four_lower (by omega) (by omega), puncture_upper (by decide : 0 < 6) four_upper_7_6 k⟩

theorem diagonal_two_four (k : Nat) : OptimalSize (Fin 3) (13+k) (11+k) 4 :=
  ⟨four_lower (by omega) (by omega), puncture_upper (by decide : 0 < 11) four_upper_13_11 k⟩

end EditCodes.HighDistance

#print axioms EditCodes.HighDistance.optimal_9_7
#print axioms EditCodes.HighDistance.optimal_10_9
#print axioms EditCodes.HighDistance.optimal_four
#print axioms EditCodes.HighDistance.optimal_10_8
#print axioms EditCodes.HighDistance.optimal_11_9
#print axioms EditCodes.HighDistance.optimal_12_10
#print axioms EditCodes.HighDistance.diagonal_one_four
#print axioms EditCodes.HighDistance.diagonal_two_four
#print axioms EditCodes.HighDistance.Frontier.possible_iff
