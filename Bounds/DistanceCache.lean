import EditCodes.Graph

namespace EditCodes.HighDistance.Frontier
open Ternary

/-- Memoize a square of a function on word numbers. -/
def square (size : Nat) (f : Nat → Nat → Nat) : Array (Array Nat) :=
  let indices := (List.range size).toArray
  indices.map (fun i => indices.map (f i))

def entry (rows : Array (Array Nat)) (i j : Nat) := (rows[i]?.getD #[])[j]?.getD 0

theorem square_eq {size i j : Nat} (hi : i < size) (hj : j < size) (f : Nat → Nat → Nat) :
    entry (square size f) i j = f i j := by
  simp [entry, square, Array.getElem?_map, hi, hj]

/-- Apply the edit recurrence until both suffixes fit in the cached square. -/
def fromSquare (size : Nat) (cached : Nat → Nat → Nat) (i j : Nat) : Nat :=
  if i < size && j < size then cached i j else
    match i,j with
    | 0,b => (word b).length
    | a,0 => (word a).length
    | a+1,b+1 =>
      min (fromSquare size cached (a/3) (b/3) + (if a%3 = b%3 then 0 else 1))
        (1 + min (fromSquare size cached (a/3) (b+1)) (fromSquare size cached (a+1) (b/3)))
termination_by i+j

private theorem fromSquare_eq (size : Nat) (f : Nat → Nat → Nat)
    (hf : ∀ i < size, ∀ j < size, f i j = distance (word i) (word j)) (i j : Nat) :
    fromSquare size f i j = distance (word i) (word j) := by
  rw [fromSquare.eq_def]
  split
  · rename_i h; simp at h; exact hf _ h.1 _ h.2
  · cases i with
    | zero => simp [word]
    | succ a => cases j with
      | zero => simp [word]
      | succ b =>
        simp only
        rw [fromSquare_eq size f hf (a/3) (b/3), fromSquare_eq size f hf (a/3) (b+1),
          fromSquare_eq size f hf (a+1) (b/3)]
        simp [word, distance_cons, Fin.mk.injEq]
termination_by i+j

/-- Each stage builds the next square from the preceding, already shared array. -/
def tables : Nat → Array (Array Nat)
  | 0 => #[]
  | k+1 =>
    let prev := tables k
    square (wordCount k) (fromSquare prev.size (entry prev))

private theorem tables_eq (depth : Nat) :
    ∀ i < (tables depth).size, ∀ j < (tables depth).size,
      entry (tables depth) i j = distance (word i) (word j) := by
  induction depth with
  | zero => simp [tables]
  | succ k ih =>
    intro i hi j hj
    simp [tables, square] at hi hj
    rw [tables, square_eq hi hj]
    exact fromSquare_eq _ _ ih i j

/-- Word lengths through six are tabulated once; the recurrence handles larger words. -/
def metric := fromSquare (tables 7).size (entry (tables 7))

theorem metric_eq (i j : Nat) : metric i j = distance (word i) (word j) :=
  fromSquare_eq _ _ (tables_eq 7) i j

end EditCodes.HighDistance.Frontier
