import EditCodes.Basic

namespace EditCodes

variable {α : Type} [DecidableEq α]

theorem distance_self_zero (w : List α) : distance w w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [distance_cons, ih]

/-- Align the two removed symbols, charging at most one edit. -/
theorem distance_le_tail_add_one (u v : List α) :
    distance u v ≤ distance u.tail v.tail + 1 := by
  cases u with
  | nil => cases v <;> simp
  | cons a u =>
    cases v with
    | nil => simp
    | cons b v =>
      simp only [List.tail_cons, distance_cons a b]
      split <;> omega

theorem distance_le_tail_of_head {z : α} {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) (h : u.headD z = v.headD z) :
    distance u v ≤ distance u.tail v.tail := by
  cases u with
  | nil => contradiction
  | cons a u =>
    cases v with
    | nil => contradiction
    | cons b v =>
      have he : a = b := h
      subst b
      simp only [List.tail_cons, distance_cons a a, if_pos rfl, Nat.add_zero]
      exact Nat.min_le_left _ _

/-- Puncturing at the left end preserves cardinality when the new distance is positive. -/
theorem puncture_code {n d : Nat} (hd : 0 < d) {C : List (List α)}
    (h : IsCode (n+1) (d+1) C) : IsCode n d (C.map List.tail) := by
  have sep : (C.map List.tail).Pairwise (fun u v => d ≤ distance u v) := by
    apply List.pairwise_map.mpr
    exact h.separated.imp (fun {u v} uv => by
      have ht := distance_le_tail_add_one u v
      omega)
  refine ⟨sep.imp (fun {u v} uv he => ?_), ?_, sep⟩
  · subst v
    rw [distance_self_zero] at uv
    omega
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hlen := h.bounded u hu
    cases u <;> simp_all

/-- Propagate an upper bound along a whole fixed-excess diagonal. -/
theorem puncture_upper {n d m : Nat} (hd : 0 < d)
    (upper : ∀ C : List (List α), IsCode n d C → C.length ≤ m) (k : Nat)
    (C : List (List α)) (h : IsCode (n+k) (d+k) C) : C.length ≤ m := by
  induction k generalizing C with
  | zero => exact upper C h
  | succ k ih => simpa using ih (C.map List.tail) (puncture_code (by omega : 0 < d+k) h)

end EditCodes
