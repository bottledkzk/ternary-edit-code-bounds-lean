import EditCodes.Basic

namespace EditCodes.HighDistance

def code97 : List (List (Fin 3)) := [
  [],
  [1,0,0,0,0,0,0,0],
  [0,0,0,1,1,1,1,1,1],
  [0,0,2,0,2,2,2,2,2],
  [1,1,1,2,2,1,1,2,0],
  [2,2,1,1,1,0,0,2,2],
  [2,2,2,2,0,2,1,0,1]]

def code108 : List (List (Fin 3)) := [
  [],
  [0,2,2,0,1,2,2,0,2,2],
  [0,0,0,0,0,0,1,2,1,1],
  [1,1,1,2,2,2,2,1,1,1],
  [1,1,2,1,0,0,0,0,0,0],
  [2,0,1,1,1,1,1,1,2,0]]

set_option maxHeartbeats 4000000 in
theorem code97_valid : IsCode 9 7 code97 := by
  constructor <;> decide +kernel

set_option maxHeartbeats 6000000 in
theorem code108_valid : IsCode 10 8 code108 := by
  constructor <;> decide +kernel

theorem lower_9_7 : ∃ C : List (List (Fin 3)),
    IsCode 9 7 C ∧ C.length = 7 ∧ ∃ w ∈ C, w.length = 9 :=
  ⟨code97, code97_valid, rfl, [0,0,0,1,1,1,1,1,1], by decide, rfl⟩

theorem lower_10_8 : ∃ C : List (List (Fin 3)),
    IsCode 10 8 C ∧ C.length = 6 ∧ ∃ w ∈ C, w.length = 10 :=
  ⟨code108, code108_valid, rfl, [1,1,2,1,0,0,0,0,0,0], by decide, rfl⟩

def code1210 : List (List (Fin 3)) := [
  [], [2,2,2,2,0,0,2,1,1,2], List.replicate 12 0,
  [0,0,1,1,1,1,1,1,1,1,1,1], [1,1,0,0,1,1,2,2,2,2,2,2]]

set_option maxHeartbeats 16000000 in
theorem code1210_valid : IsCode 12 10 code1210 := by
  constructor <;> decide +kernel

theorem lower_12_10 : ∃ C : List (List (Fin 3)),
    IsCode 12 10 C ∧ C.length = 5 ∧ ∃ w ∈ C, w.length = 12 :=
  ⟨code1210, code1210_valid, rfl, List.replicate 12 0, by simp [code1210], by simp⟩

end EditCodes.HighDistance
