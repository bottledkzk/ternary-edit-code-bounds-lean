import Bounds.Frontier

namespace EditCodes.HighDistance.Frontier
open Ternary

private theorem length_of_number_lt (r : Nat) (i : Nat) (h : i < wordCount r) :
    (word i).length ≤ r := by
  induction r generalizing i with
  | zero => have : i = 0 := by simpa [wordCount] using h
            simp [this, word]
  | succ r ih =>
    cases i with
    | zero => simp [word]
    | succ i =>
      simp only [wordCount] at h
      simpa only [word, List.length_cons, Nat.succ_le_succ_iff] using ih (i/3) (by omega)

private theorem child_length {u v : Nat} (h : v ∈ children u) :
    (word v).length = (word u).length+1 := by
  simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl
  · rw [word, show 3*u/3 = u by omega]; rfl
  · rw [word, show (3*u+1)/3 = u by omega]; rfl
  · rw [word, show (3*u+2)/3 = u by omega]; rfl

private theorem initial_sound (finish : List Nat → Bool) (bound m low : Nat) (acc : List Nat)
    (ha : ∀ i ∈ acc, i < bound) (yes : initial finish bound m low acc = true) :
    ∃ xs, xs.length = acc.length+m ∧ (∀ i ∈ xs, i < bound) ∧ finish xs = true := by
  induction m generalizing low acc with
  | zero => exact ⟨acc.reverse, by simp, fun i hi => ha i (by simpa using hi), yes⟩
  | succ m ih =>
    obtain ⟨off,ho,hs⟩ := List.any_eq_true.mp yes
    have hb : off < bound-low := List.mem_range.mp ho
    obtain ⟨xs,len,hx,ok⟩ := ih _ _ (by
      intro i hi; rcases List.mem_cons.mp hi with rfl|h
      · omega
      · exact ha _ h) hs
    exact ⟨xs,by simp only [List.length_cons] at len; omega,hx,ok⟩

private theorem pickRows_sound (dist : Nat → Nat → Nat) (t : Nat) (finish : List Nat → Bool)
    (P : Nat → Prop) (xs acc : List Nat) (rows : ∀ x ∈ xs, ∀ v ∈ children x, P v)
    (prev : ∀ v ∈ acc, P v) (sep : acc.reverse.Pairwise (fun u v => t ≤ dist u v))
    (yes : pickRows dist t finish xs acc = true) :
    ∃ ys, ys.length = acc.length+xs.length ∧ (∀ v ∈ ys, P v) ∧
      ys.Pairwise (fun u v => t ≤ dist u v) ∧ finish ys = true := by
  induction xs generalizing acc with
  | nil => exact ⟨acc.reverse,by simp,fun v hv => prev v (by simpa using hv),sep,yes⟩
  | cons x xs ih =>
    obtain ⟨v,hv,conditions⟩ := List.any_eq_true.mp yes
    obtain ⟨near,more⟩ := Bool.and_eq_true_iff.mp conditions
    obtain ⟨ys,len,hy,hs,ok⟩ := ih (v :: acc) (fun z hz => rows z (by simp [hz]))
      (by intro z hz; rcases List.mem_cons.mp hz with rfl|h
          · exact rows _ (by simp) _ hv
          · exact prev _ h)
      (by rw [List.reverse_cons, List.pairwise_append]
          refine ⟨sep,by simp,?_⟩
          intro u hu w hw; obtain rfl : w = v := by simpa using hw
          exact of_decide_eq_true (List.all_eq_true.mp near _ (by simpa using hu))) more
    exact ⟨ys,by simp only [List.length_cons] at len ⊢; omega,hy,hs,ok⟩

private theorem walk_sound (d target gain k : Nat) (xs : List Nat) (lo hi : Nat)
    (limits : ∀ i ∈ xs, lo ≤ (word i).length ∧ (word i).length ≤ hi)
    (sep : xs.Pairwise (fun i j => d-k ≤ metric i j))
    (yes : walk metric d target gain k xs = true) :
    ∃ ws : List Word, ws.length = xs.length ∧
      (∀ w ∈ ws, lo+k ≤ w.length ∧ w.length ≤ hi+k) ∧ ws.Pairwise (fun u v => d ≤ distance u v) := by
  induction k generalizing xs lo hi with
  | zero =>
    refine ⟨xs.map word, by simp, ?_, List.pairwise_map.mpr ?_⟩
    · intro w hw; obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hw; simpa using limits i hi'
    · simpa only [Nat.sub_zero,metric_eq] using sep
  | succ k ih =>
    obtain ⟨_,next⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨ys,len,hy,hs,ok⟩ := pickRows_sound _ _ _ (fun j =>
      lo+1 ≤ (word j).length ∧ (word j).length ≤ hi+1) xs []
      (fun i hi' v hv => by dsimp only; rw [child_length hv]; have := limits i hi'; omega)
      (by simp) (by simp) next
    obtain ⟨ws,lw,hw,sep'⟩ := ih ys (lo+1) (hi+1) hy hs ok
    refine ⟨ws, by simpa using lw.trans len, fun w hm => ?_,sep'⟩
    have := hw w hm; omega

/-- An exact criterion, including the direction that recovers actual codewords
from an accepting computation. Only the alphabet and the gain certificate are fixed. -/
theorem possible_iff {r d m gain : Nat} (hd : 0 < d) (hc : columnOK m gain = true) :
    possible r d m gain = true ↔ ∃ ws : List Word, ws.length = m ∧
      (∀ w ∈ ws, d ≤ w.length ∧ w.length ≤ d+r) ∧ ws.Pairwise (fun u v => d ≤ distance u v) := by
  constructor
  · intro yes
    obtain ⟨xs,len,limits,good⟩ := initial_sound _ _ _ _ [] (by simp) yes
    obtain ⟨ws,lw,hw,hs⟩ := walk_sound d _ gain d xs 0 r
      (fun i hi => ⟨Nat.zero_le _,length_of_number_lt r i (limits i hi)⟩)
      (by apply List.pairwise_of_forall; simp) good
    exact ⟨ws,by simpa using lw.trans len,fun w h => by simpa [Nat.add_comm] using hw w h,hs⟩
  · rintro ⟨ws,lw,limits,sep⟩
    cases e : possible r d m gain with
    | true => rfl
    | false =>
      have sep' : (([] : Word) :: ws).Pairwise (fun u v => d ≤ distance u v) :=
        List.pairwise_cons.mpr ⟨fun w hw => by simpa using (limits w hw).1, sep⟩
      have code : IsCode (d+r) d (([] : Word) :: ws) := by
        refine ⟨sep'.imp (fun {u v} huv he => ?_), ?_, sep'⟩
        · subst v; rw [distance_self_zero] at huv; omega
        · intro w hw; rcases List.mem_cons.mp hw with rfl|h
          · simp
          · exact (limits w h).2
      have bound := upper_of_impossible hc e _ code
      simp [lw] at bound; omega

end EditCodes.HighDistance.Frontier
