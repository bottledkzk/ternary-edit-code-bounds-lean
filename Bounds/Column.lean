import Bounds.Puncture

namespace EditCodes.HighDistance

private abbrev W := List (Fin 3)

private def same (a b : Fin 3) := if a = b then 1 else 0

/-- The four symbols in one column determine six pairs. At least one pair agrees. -/
private theorem column :
    ∀ a b c e : Fin 3, 1 ≤ same a b + same a c + same a e + same b c + same b e + same c e := by
  decide

theorem four_agreements (k : Nat) (a b c e : W)
    (ha : k ≤ a.length) (hb : k ≤ b.length) (hc : k ≤ c.length) (he : k ≤ e.length) :
    k ≤ agreements a b + agreements a c + agreements a e +
      agreements b c + agreements b e + agreements c e := by
  induction k generalizing a b c e with
  | zero => omega
  | succ k ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        cases c with
        | nil => simp at hc
        | cons z c =>
          cases e with
          | nil => simp at he
          | cons t e =>
            simp only [List.length_cons, Nat.succ_le_succ_iff] at ha hb hc he
            have hsum := ih a b c e ha hb hc he
            have hcol := column x y z t
            simp only [same] at hcol
            simp only [agreements]
            omega

/-- Four long ternary words force at least d agreements in the first d columns,
whereas the six pairs can have at most n-d agreements apiece. -/
theorem upper_four {n d : Nat} (gap : 6 * (n-d) < d) (C : List W) (h : IsCode n d C) :
    C.length ≤ 4 := by
  have hc := length_le_long_add_one h.separated
  suffices hl : (longWords d C).length ≤ 3 by omega
  generalize hs : longWords d C = ws
  have long (w : W) (hw : w ∈ ws) : w ∈ C ∧ d ≤ w.length := mem_longWords.mp (hs ▸ hw)
  have sub : ws.Sublist C := hs ▸ List.filter_sublist
  have sep := h.separated.sublist sub
  match ws with
  | [] | [_] | [_,_] | [_,_,_] => simp
  | a :: b :: c :: e :: tail =>
    have al := long a (by simp)
    have bl := long b (by simp)
    have cl := long c (by simp)
    have el := long e (by simp)
    have sum := four_agreements d a b c e al.2 bl.2 cl.2 el.2
    obtain ⟨sa, sep⟩ := List.pairwise_cons.mp sep
    obtain ⟨sb, sep⟩ := List.pairwise_cons.mp sep
    obtain ⟨sc, _⟩ := List.pairwise_cons.mp sep
    have cap {u v : W} (hu : u ∈ C) (hv : v ∈ C) (huv : d ≤ distance u v) :
        agreements u v ≤ n-d := by
      have hdist := distance_add_matches_le u v
      have hu' := h.bounded _ hu
      have hv' := h.bounded _ hv
      omega
    have ab := cap al.1 bl.1 (sa b (by simp))
    have ac := cap al.1 cl.1 (sa c (by simp))
    have ae := cap al.1 el.1 (sa e (by simp))
    have bc := cap bl.1 cl.1 (sb c (by simp))
    have be := cap bl.1 el.1 (sb e (by simp))
    have ce := cap cl.1 el.1 (sc e (by simp))
    omega

private theorem constant_distance {α : Type} [DecidableEq α] (a b : α) (ne : a ≠ b) (m n : Nat) :
    distance (List.replicate m a) (List.replicate n b) = max m n := by
  match m, n with
  | 0, n => simp
  | m+1, 0 => simp
  | m+1, n+1 =>
    simp only [List.replicate_succ, distance_cons, if_neg ne]
    have h₀ := constant_distance a b ne m n
    have h₁ := constant_distance a b ne m (n+1)
    have h₂ := constant_distance a b ne (m+1) n
    simp only [List.replicate_succ] at h₁ h₂
    omega
termination_by m+n

/-- The empty word and the three constant words attain the four-word bound. -/
theorem optimal_four {n d : Nat} (hdn : d ≤ n) (gap : 6 * (n-d) < d) :
    OptimalSize (Fin 3) n d 4 := by
  let w := fun (c : Fin 3) => List.replicate n c
  let C : List W := [[], w 0, w 1, w 2]
  have positive : 0 < d := by omega
  have sep : C.Pairwise (fun u v => d ≤ distance u v) := by
    simp [C, List.pairwise_cons, w, constant_distance, hdn]
  have hc : IsCode n d C := by
    refine ⟨sep.imp (fun {u v} uv he => ?_), ?_, sep⟩
    · subst v; rw [distance_self_zero] at uv; omega
    · intro u hu
      simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp [w]
  exact ⟨⟨C, hc, rfl, w 0, by simp [C], by simp [w]⟩, upper_four gap⟩

end EditCodes.HighDistance
