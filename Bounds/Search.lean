import EditCodes.Decision

namespace EditCodes.Search

/-- Choose a clique in the strong graph, keeping common neighbours in the weak graph. -/
def selectMixed (strong weak : Neighbours) (finish : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, common => finish common
  | k+1, pool, common =>
    (members pool).any fun v =>
      selectMixed strong weak finish k (below (pool &&& strong v) v) (common &&& weak v)

def parallelMixed (strong weak : Neighbours) (finish : Nat → Bool) (k pool common : Nat) : Bool :=
  let tasks := (members pool).map fun v => Task.spawn fun _ =>
    selectMixed strong weak finish k (below (pool &&& strong v) v) (common &&& weak v)
  tasks.any Task.get

theorem parallelMixed_eq (strong weak : Neighbours) (finish : Nat → Bool) (k pool common : Nat) :
    parallelMixed strong weak finish k pool common = selectMixed strong weak finish (k+1) pool common := by
  simp [parallelMixed, selectMixed, List.any_map, Function.comp_def, Task.spawn]

theorem selectMixed_complete (strong weak : Neighbours) (finish : Nat → Bool)
    (xs ys : List Nat) (pool common : Nat) (nd : xs.Nodup) (hs : Complete strong xs)
    (hw : ∀ u ∈ xs, ∀ v ∈ ys, (weak u).testBit v = true)
    (hin : Inside xs pool) (hy : Inside ys common)
    (done : ∀ mask, Inside ys mask → finish mask = true) :
    selectMixed strong weak finish xs.length pool common = true := by
  cases he : xs.max? with
  | none =>
    have hx : xs = [] := by
      cases xs with
      | nil => rfl
      | cons a as => simp [List.max?_cons] at he
    subst xs
    exact done _ hy
  | some v =>
    obtain ⟨hv, hmax⟩ := List.max?_eq_some_iff'.mp he
    let rest := xs.erase v
    have hr := List.length_erase_of_mem hv
    have hp := List.length_pos_of_mem hv
    have heq : xs.length = rest.length + 1 := by dsimp [rest]; omega
    rw [heq, selectMixed, List.any_eq_true]
    refine ⟨v, mem_members (hin v hv), ?_⟩
    have hm (u) (hu : u ∈ rest) := nd.mem_erase_iff.mp hu
    apply selectMixed_complete strong weak finish rest ys _ _ (nd.erase v)
    · exact fun u hu w hw' => hs u (hm u hu).2 w (hm w hw').2
    · exact fun u hu => hw u (hm u hu).2
    · intro u hu
      obtain ⟨hne, hxs⟩ := hm u hu
      have hlt := Nat.lt_of_le_of_ne (hmax u hxs) hne
      simp [below_bit, hin u hxs, hs v hv u hxs (Ne.symm hne), hlt]
    · exact fun u hu => by simp [hy u hu, hw v hv u hu]
    · exact done
termination_by xs.length
decreasing_by omega

end EditCodes.Search

namespace EditCodes.HighDistance
open Search Ternary

def fourClique (g : Neighbours) (mask : Nat) : Bool :=
  choose g (fun _ => true) 4 mask 0

theorem fourClique_of (g : Neighbours) (ys : List Nat) (h4 : ys.length = 4)
    (nd : ys.Nodup) (hg : Complete g ys) {mask : Nat} (hy : Inside ys mask) :
    fourClique g mask = true := by
  unfold fourClique
  rw [← h4]
  exact choose_complete g _ ys [] mask 0 nd hg (by simp) hy (by simp [Inside]) (by simp)

/-- A strong triangle with a weak four-clique in its weak common neighbourhood. -/
def obstruction (size : Nat) : Bool :=
  let weak := adjacency (graphAt size 6)
  let strong := adjacency (graphAt size 7)
  parallelMixed strong weak (fourClique weak) 2 longMask longMask

end EditCodes.HighDistance
