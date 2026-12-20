import Mathlib

namespace Q473Plus.Effect.Payload.HilbertSingle

theorem binary_bound (P : List Bool → Prop) (down : ∀ l b, P (l ++ [b]) → P l)
    (noPath : ∀ a : ℕ → Bool, ∃ n, ¬ P (List.ofFn (fun i : Fin n => a i.val))) :
    ∃ n : ℕ, ∀ l, P l → l.length ≤ n := by
  classical
  by_contra h
  push_neg at h
  let tall := fun l : List Bool => ∀ n : ℕ, ∃ s : List Bool, P (l ++ s) ∧ n < s.length
  have root : tall [] := by
    simpa [tall] using h
  have child (l : List Bool) (hl : tall l) : ∃ b : Bool, tall (l ++ [b]) := by
    by_contra bad
    unfold tall at bad
    push_neg at bad
    obtain ⟨m, hm⟩ := bad false
    obtain ⟨n, hn⟩ := bad true
    obtain ⟨s, hs, hlen⟩ := hl (m + n + 1)
    cases s with
    | nil => simp at hlen
    | cons b s =>
      rw [List.length_cons] at hlen
      cases b
      · have := hm s (by simpa using hs)
        omega
      · have := hn s (by simpa using hs)
        omega
  let step : {l // tall l} → Bool := fun l => (child l.val l.property).choose
  let nodes : ℕ → {l // tall l} := Nat.rec (motive := fun _ => {l // tall l}) ⟨[], root⟩ fun _ l =>
    ⟨l.val ++ [step l], (child l.val l.property).choose_spec⟩
  let a : ℕ → Bool := fun n => step (nodes n)
  have path_eq (n : ℕ) : List.ofFn (fun i : Fin n => a i.val) = (nodes n).val := by
    induction n with
    | zero => simp [nodes]
    | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append]
      change List.ofFn (fun i : Fin n => a i.val) ++ [a n] = _
      rw [ih]

  have cut (s l : List Bool) : P (l ++ s) → P l := by
    induction s generalizing l with
    | nil => simp
    | cons b s ih =>
      intro hs
      exact down l b (ih (l ++ [b]) (by simpa using hs))
  obtain ⟨n, hn⟩ := noPath a
  rw [path_eq] at hn
  obtain ⟨s, hs, _⟩ := (nodes n).property 0
  exact hn (cut s _ hs)

end Q473Plus.Effect.Payload.HilbertSingle
