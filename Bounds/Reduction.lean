import Bounds.Puncture
import Bounds.Search
import EditCodes.Reduction

namespace EditCodes.HighDistance
open Search Ternary

private def lead (w : Word) : Fin 3 := w.headD 0
private def colourClass (ws : List Word) (c : Fin 3) := ws.filter (fun w => decide (lead w = c))
private def vertex (w : Word) := number w.tail

private theorem colour_count (ws : List Word) :
    (colourClass ws 0).length + (colourClass ws 1).length + (colourClass ws 2).length = ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    have values : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases values (lead x) with e | e | e <;> simp [colourClass, e] at ih ⊢ <;> omega

/-- Seven long words imply a strong triangle and four mutually weak neighbours. -/
theorem obstruction_of_seven (ws : List Word) (h : IsCode 9 7 ws) (h7 : ws.length = 7)
    (hlong : ∀ w ∈ ws, 7 ≤ w.length) : obstruction universeSize = true := by
  let g := fun d => adjacency (graphAt universeSize d)
  have bounds (w : Word) (hw : w ∈ ws) : vertex w < universeSize ∧ 6 ≤ w.tail.length := by
    have hb := h.bounded _ hw
    have hl := hlong _ hw
    exact ⟨number_lt (n := 8) (by simp only [List.length_tail]; omega),
      by simp only [List.length_tail]; omega⟩
  have separated {u v : Word} (hu : u ∈ ws) (hv : v ∈ ws) (ne : u ≠ v) : 7 ≤ distance u v :=
    rel_of_distinct_mem (R := fun a b => 7 ≤ distance a b)
      (fun a b hab => Nat.le_trans hab (Nat.le_of_eq (distance_comm a b))) h.separated hu hv ne
  have edge {d : Nat} (hd : 0 < d) {u v : Word} (hu : u ∈ ws) (hv : v ∈ ws)
      (he : d ≤ distance u.tail v.tail) : (g d (vertex u)).testBit (vertex v) = true := by
    change ((graphAt universeSize d)[vertex u]?.getD 0).testBit (vertex v) = true
    rw [graphAt_bit hd (bounds u hu).1 (bounds v hv).1]
    simpa [vertex] using he
  have weak {u v : Word} (hu : u ∈ ws) (hv : v ∈ ws) (ne : u ≠ v) :
      (g 6 (vertex u)).testBit (vertex v) = true := by
    have hsep := separated hu hv ne
    have ht := distance_le_tail_add_one u v
    exact edge (by decide) hu hv (by omega)
  have inside (xs : List Word) (hsub : xs ⊆ ws) : Inside (xs.map vertex) longMask := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hb, hl⟩ := bounds w (hsub hw)
    exact longMask_bit hb (by simpa [vertex] using hl)
  have nd : (ws.map vertex).Nodup := by
    apply List.pairwise_map.mpr
    apply h.separated.imp
    intro u v hs he
    have ht : u.tail = v.tail := by simpa [vertex] using congrArg word he
    have hstep := distance_le_tail_add_one u v
    rw [ht, distance_self_zero] at hstep
    omega
  obtain ⟨c, three⟩ : ∃ c : Fin 3, 3 ≤ (colourClass ws c).length := by
    have hall := colour_count ws
    by_cases h0 : 3 ≤ (colourClass ws 0).length
    · exact ⟨0,h0⟩
    by_cases h1 : 3 ≤ (colourClass ws 1).length
    · exact ⟨1,h1⟩
    exact ⟨2, by omega⟩
  let picked := (colourClass ws c).take 3
  have hlen : picked.length = 3 := List.length_take_of_le three
  have hsub : picked.Sublist ws := (List.take_sublist _ _).trans List.filter_sublist
  have mono {w : Word} (hw : w ∈ picked) : lead w = c :=
    of_decide_eq_true (List.mem_filter.mp ((List.take_sublist _ _).subset hw)).2
  obtain ⟨rest, hp⟩ := hsub.exists_perm_append
  have hr : rest ⊆ ws := fun w hw => hp.mem_iff.mpr (List.mem_append_right _ hw)
  have rest4 : (rest.map vertex).length = 4 := by
    have hh := hp.length_eq
    rw [List.length_append, hlen, h7] at hh
    simp only [List.length_map]; omega
  have ndall : (picked.map vertex ++ rest.map vertex).Nodup := by
    simpa using (hp.map vertex).nodup_iff.mp nd
  obtain ⟨np,nr,disjoint⟩ := List.pairwise_append.mp ndall
  have strong : Complete (g 7) (picked.map vertex) := by
    intro i hi j hj ne
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    have hu' := hsub.subset hu
    have hv' := hsub.subset hv
    have nonempty (w : Word) (hw : w ∈ ws) : w ≠ [] := by
      have hl := hlong w hw
      intro he; simp [he] at hl
    apply edge (by decide) hu' hv'
    exact Nat.le_trans (separated hu' hv' (fun e => ne (congrArg vertex e)))
      (distance_le_tail_of_head (nonempty _ hu') (nonempty _ hv') ((mono hu).trans (mono hv).symm))
  have cross : ∀ i ∈ picked.map vertex, ∀ j ∈ rest.map vertex, (g 6 i).testBit j = true := by
    intro i hi j hj
    have ne := disjoint i hi j hj
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    exact weak (hsub.subset hu) (hr hv) (fun e => ne (congrArg vertex e))
  have four : Complete (g 6) (rest.map vertex) := by
    intro i hi j hj ne
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    exact weak (hr hu) (hr hv) (fun e => ne (congrArg vertex e))
  unfold obstruction
  rw [parallelMixed_eq]
  change selectMixed (g 7) (g 6) (fourClique (g 6)) 3 longMask longMask = true
  have picked3 : (picked.map vertex).length = 3 := by simpa using hlen
  rw [← picked3]
  exact selectMixed_complete _ _ _ _ _ _ _ np strong cross (inside _ hsub.subset) (inside _ hr)
    (fun _ hm => fourClique_of _ _ rest4 nr four hm)

theorem upper_9_7_of (no : obstruction universeSize = false) (C : List Word) (h : IsCode 9 7 C) :
    C.length ≤ 7 := by
  have count := length_le_long_add_one h.separated
  by_cases many : 7 ≤ (longWords 7 C).length
  · let ws := (longWords 7 C).take 7
    have sub : ws.Sublist C := (List.take_sublist _ _).trans List.filter_sublist
    have hc : IsCode 9 7 ws := ⟨h.nodup.sublist sub, fun w hw => h.bounded _ (sub.subset hw),
      h.separated.sublist sub⟩
    have yes := obstruction_of_seven ws hc (List.length_take_of_le many) (fun w hw =>
      (mem_longWords.mp ((List.take_sublist _ _).subset hw)).2)
    simp [no] at yes
  · omega

end EditCodes.HighDistance
