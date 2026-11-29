import Bounds.Puncture
import Bounds.DistanceCache
import EditCodes.Reduction

namespace EditCodes.HighDistance.Frontier
open Ternary

/-- Sum a quantity over the unordered pairs of row positions. The order of the
arguments follows the list, including when two intermediate suffixes coincide. -/
def pairSum (f : α → α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => (xs.map (f x)).sum + pairSum f xs

theorem pairSum_map (f : β → β → Nat) (g : α → β) (xs : List α) :
    pairSum f (xs.map g) = pairSum (fun x y => f (g x) (g y)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pairSum, List.map_map, Function.comp_def, ih]

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => n + pairs n

private theorem lowerSum {f : α → α → Nat} {d : Nat} {xs : List α}
    (h : xs.Pairwise (fun x y => d ≤ f x y)) : pairs xs.length * d ≤ pairSum f xs := by
  induction xs with
  | nil => simp [pairs, pairSum]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp h
    have row : ∀ ys : List α, (∀ y ∈ ys, d ≤ f x y) → ys.length*d ≤ (ys.map (f x)).sum := by
      intro ys; induction ys with
      | nil => simp
      | cons y ys hy => intro hh; simpa [Nat.succ_mul, Nat.add_comm] using
          Nat.add_le_add (hh y (by simp)) (hy (fun z hz => hh z (by simp [hz])))
    simpa [pairs, pairSum, Nat.add_mul] using Nat.add_le_add (row xs hx) (ih ht)

def letters : List (Fin 3) := [0,1,2]

private theorem mem_letters (a : Fin 3) : a ∈ letters := by
  have : ∀ b : Fin 3, b ∈ letters := by decide
  exact this a

def columns : Nat → List (List (Fin 3))
  | 0 => [[]]
  | m+1 => letters.flatMap (fun a => (columns m).map (a :: ·))

private theorem mem_columns (xs : List (Fin 3)) : xs ∈ columns xs.length := by
  induction xs with
  | nil => simp [columns]
  | cons x xs ih => simpa only [List.length_cons, columns, List.mem_flatMap] using
      ⟨x, mem_letters x, List.mem_map.mpr ⟨xs, ih, rfl⟩⟩

def mismatch (a b : Fin 3) := if a = b then 0 else 1

/-- Upper bound on the total pairwise increase caused by one ternary column. -/
def columnOK (m gain : Nat) : Bool :=
  (columns m).all (fun cs => decide (pairSum mismatch cs ≤ gain))

private theorem stripSum (xs : List Word) (hne : ∀ w ∈ xs, w ≠ []) :
    pairSum distance xs ≤ pairSum distance (xs.map List.tail) +
      pairSum mismatch (xs.map (fun w => w.headD 0)) := by
  simp only [pairSum_map]
  have step (x y : Word) (hx : x ≠ []) (hy : y ≠ []) :
      distance x y ≤ distance x.tail y.tail + mismatch (x.headD 0) (y.headD 0) := by
    cases x with
    | nil => contradiction
    | cons a x => cases y with
      | nil => contradiction
      | cons b y => exact Nat.min_le_left _ _
  induction xs with
  | nil => simp [pairSum]
  | cons x xs ih =>
    have hx := hne x (by simp)
    have ht := fun w (hw : w ∈ xs) => hne w (by simp [hw])
    have row : ∀ ys : List Word, (∀ v ∈ ys, v ≠ []) →
        (ys.map (distance x)).sum ≤ (ys.map (fun y => distance x.tail y.tail)).sum +
          (ys.map (fun y => mismatch (x.headD 0) (y.headD 0))).sum := by
      intro ys; induction ys with
      | nil => simp
      | cons y ys hy =>
        intro hh
        have a := step x y hx (hh y (by simp))
        have b := hy (fun v hv => hh v (by simp [hv]))
        simp only [List.map_cons, List.sum_cons]; omega
    have a := row xs ht
    have b := ih ht
    simp only [pairSum]
    exact Nat.le_trans (Nat.add_le_add a b) (Nat.le_of_eq (by ac_rfl))

/-- Necessary conditions on a tuple of suffixes after k common columns are removed. -/
theorem cut {gain : Nat} (k : Nat) (xs : List Word) (hl : ∀ w ∈ xs, k ≤ w.length)
    (hc : columnOK xs.length gain = true) :
    pairSum distance xs ≤ pairSum distance (xs.map (List.drop k)) + k * gain := by
  induction k generalizing xs with
  | zero => simp [show (List.drop 0 : Word → Word) = id by funext w; simp]
  | succ k ih =>
    have ne (w : Word) (hw : w ∈ xs) : w ≠ [] := by
      have := hl w hw; intro e; simp [e] at this
    have hm : xs.map (fun w => w.headD 0) ∈ columns xs.length := by
      simpa only [List.length_map] using mem_columns (xs.map (fun w => w.headD 0))
    have c := List.all_eq_true.mp hc _ hm
    have col : pairSum mismatch (xs.map (fun w => w.headD 0)) ≤ gain := of_decide_eq_true c
    have a := stripSum xs ne
    have b := ih (xs.map List.tail) (by
      intro v hv; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      have := hl w hw; simp [List.length_tail]; omega) (by simpa using hc)
    have eq : ∀ w : Word, w.tail.drop k = w.drop (k+1) := by intro w; cases w <;> simp
    simp only [List.map_map, Function.comp_def, eq] at b
    change pairSum distance (xs.map List.tail) ≤ pairSum distance (xs.map (List.drop (k+1))) + k*gain at b
    rw [Nat.succ_mul]; omega

private theorem dropBound (k : Nat) (x y : Word) :
    distance x y ≤ distance (x.drop k) (y.drop k) + k := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have a := distance_le_tail_add_one x y
    have b := ih x.tail y.tail
    have eq : ∀ w : Word, w.tail.drop k = w.drop (k+1) := by intro w; cases w <;> simp
    rw [eq,eq] at b; omega

def children (i : Nat) : List Nat := [3*i+1, 3*i+2, 3*i+3]

private theorem child_number {w : Word} (h : w ≠ []) : number w ∈ children (number w.tail) := by
  cases w with
  | nil => contradiction
  | cons a w =>
    have e : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
    rcases e with a0|a1|a2 <;> simp [number, children, *] <;> omega

/-- Choose one child per row. Check each pair as soon as its second row is chosen. -/
def pickRows (dist : Nat → Nat → Nat) (t : Nat) (finish : List Nat → Bool) :
    List Nat → List Nat → Bool
  | [], acc => finish acc.reverse
  | x :: xs, acc => (children x).any fun v =>
    acc.all (fun u => decide (t ≤ dist u v)) && pickRows dist t finish xs (v :: acc)

private inductive Children : List Nat → List Nat → Prop
  | nil : Children [] []
  | cons : y ∈ children x → Children xs ys → Children (x :: xs) (y :: ys)

private theorem pickRows_complete (dist : Nat → Nat → Nat) (t : Nat) (finish : List Nat → Bool)
    {xs ys : List Nat} (h : Children xs ys) (acc : List Nat)
    (sep : (acc.reverse ++ ys).Pairwise (fun u v => t ≤ dist u v))
    (yes : finish (acc.reverse ++ ys) = true) : pickRows dist t finish xs acc = true := by
  induction h generalizing acc with
  | nil => simpa [pickRows] using yes
  | @cons x y xs ys hy _ ih =>
    rw [pickRows, List.any_eq_true]
    refine ⟨y,hy,Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, ?_⟩⟩
    · intro u hu
      exact decide_eq_true ((List.pairwise_append.mp sep).2.2 u (by simpa) y (by simp))
    · apply ih
      · simpa [List.reverse_cons, List.append_assoc] using sep
      · simpa [List.reverse_cons, List.append_assoc] using yes

/-- k columns remain to be recovered. The distance sum in these columns can
increase by at most k * gain. At k = 0 all pair distances have been checked. -/
def walk (dist : Nat → Nat → Nat) (d target gain : Nat) : Nat → List Nat → Bool
  | 0, xs => decide (target ≤ pairSum dist xs)
  | k+1, xs => decide (target ≤ pairSum dist xs + (k+1)*gain) &&
      pickRows dist (d-k) (walk dist d target gain k) xs []

def initial (finish : List Nat → Bool) (bound : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, acc => finish acc.reverse
  | m+1, low, acc => (List.range (bound-low)).any fun off =>
      initial finish bound m (low+off) ((low+off) :: acc)

private theorem initial_complete (finish : List Nat → Bool) (bound : Nat) (xs : List Nat)
    (sorted : xs.Pairwise (· ≤ ·)) (acc : List Nat) (low : Nat)
    (limits : ∀ x ∈ xs, low ≤ x ∧ x < bound) (yes : finish (acc.reverse ++ xs) = true) :
    initial finish bound xs.length low acc = true := by
  induction xs generalizing acc low with
  | nil => simpa [initial] using yes
  | cons x xs ih =>
    have hx := limits x (by simp)
    obtain ⟨hs,ht⟩ := List.pairwise_cons.mp sorted
    simp only [List.length_cons, initial, List.any_eq_true, List.mem_range]
    refine ⟨x-low, by omega, ?_⟩
    rw [show low + (x-low) = x by omega]
    apply ih ht
    · intro y hy; exact ⟨hs _ hy, (limits _ (by simp [hy])).2⟩
    · simpa [List.reverse_cons, List.append_assoc] using yes

abbrev ids (xs : List Word) (k : Nat) := xs.map (fun w => number (w.drop k))

private theorem ids_children (xs : List Word) (k : Nat) (hl : ∀ w ∈ xs, k < w.length) :
    Children (ids xs (k+1)) (ids xs k) := by
  induction xs with
  | nil => exact .nil
  | cons w ws ih =>
    apply Children.cons
    · have hw := hl w (by simp)
      have hn : w.drop k ≠ [] := by intro e; have := congrArg List.length e; simp at this; omega
      simpa only [List.tail_drop] using child_number hn
    · exact ih (fun v hv => hl v (by simp [hv]))

private theorem walk_complete (d gain : Nat) (xs : List Word) (k : Nat) (hk : k ≤ d)
    (long : ∀ w ∈ xs, d ≤ w.length) (hc : columnOK xs.length gain = true)
    (sep : xs.Pairwise (fun u v => d ≤ distance u v)) :
    walk metric d (pairs xs.length * d) gain k (ids xs k) = true := by
  have score : pairs xs.length*d ≤ pairSum metric (ids xs k) + k*gain := by
    have h := cut k xs (fun w hw => Nat.le_trans hk (long w hw)) hc
    simpa only [ids, pairSum_map, metric_eq, word_number] using Nat.le_trans (lowerSum sep) h
  induction k with
  | zero => simpa [walk] using score
  | succ k ih =>
    simp only [walk, decide_eq_true score, Bool.true_and]
    apply pickRows_complete _ _ _ (ids_children xs k (fun w hw => Nat.lt_of_lt_of_le (by omega) (long w hw))) []
    · simpa only [List.reverse_nil, List.nil_append, ids, List.pairwise_map, metric_eq, word_number]
        using sep.imp (fun {u v} h => show d-k ≤ distance (u.drop k) (v.drop k) by
          have := dropBound k u v; omega)
    · exact ih (by omega) (by
        have h := cut k xs (fun w hw => Nat.le_trans (by omega : k ≤ d) (long w hw)) hc
        simpa only [ids, pairSum_map, metric_eq, word_number] using Nat.le_trans (lowerSum sep) h)

/-- A true result represents m long words; a false result certifies the upper
bound m for a code that can also contain a single short word. -/
def possible (r d m gain : Nat) : Bool :=
  initial (walk metric d (pairs m*d) gain d) (wordCount r) m 0 []

theorem upper_of_impossible {r d m gain : Nat} (hc : columnOK m gain = true)
    (no : possible r d m gain = false) (C : List Word) (h : IsCode (d+r) d C) :
    C.length ≤ m := by
  have count := length_le_long_add_one h.separated
  by_cases many : m ≤ (longWords d C).length
  · let ws := (longWords d C).take m
    have len : ws.length = m := List.length_take_of_le many
    have sub : ws.Sublist C := (List.take_sublist _ _).trans List.filter_sublist
    let key := fun w : Word => number (w.drop d)
    let le := fun u v : Word => decide (key u ≤ key v)
    let ys := ws.mergeSort le
    have hp : ys.Perm ws := List.mergeSort_perm _ _
    have ly : ys.length = m := hp.length_eq.trans len
    have mem (w : Word) (hw : w ∈ ys) := hp.mem_iff.mp hw
    have long (w : Word) (hw : w ∈ ys) : d ≤ w.length :=
      (mem_longWords.mp ((List.take_sublist _ _).subset (mem w hw))).2
    have sep := hp.symm.pairwise (h.separated.sublist sub) (fun {a b} hab => by
      rwa [distance_comm b a])
    have ordered : (ids ys d).Pairwise (· ≤ ·) := by
      apply List.pairwise_map.mpr
      have hs : ys.Pairwise (fun a b => le a b = true) := List.sorted_mergeSort (le := le)
        (fun a b c ab bc => by simpa [le] using Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
        (fun a b => by simp [le]; omega) ws
      exact hs.imp (fun h => of_decide_eq_true h)
    have yes := initial_complete (walk metric d (pairs m*d) gain d) (wordCount r)
      (ids ys d) ordered [] 0 (by
        intro i hi; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi
        have hb := h.bounded w (sub.subset (mem w hw))
        exact ⟨Nat.zero_le _, number_lt (by simp; omega)⟩) (by
        simpa [ly] using walk_complete d gain ys d (Nat.le_refl _) long (by simpa [ly] using hc) sep)
    have contra : possible r d m gain = true := by simpa only [possible, ids, List.length_map, ly] using yes
    simp [no] at contra
  · omega

end EditCodes.HighDistance.Frontier
