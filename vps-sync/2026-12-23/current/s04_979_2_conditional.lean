import Mathlib

namespace Q473Plus.Effect.Search979

variable {A C : Type*}

/-- A round includes every shorter word, including the empty code. -/
def round (alphabet : List A) : ℕ → List (List A)
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap (fun a => (round alphabet n).map (List.cons a))

theorem reaches (alphabet : List A) (full : ∀ a, a ∈ alphabet)
    (w : List A) (n : ℕ) (h : w.length ≤ n) : w ∈ round alphabet n := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp [round]
    | cons a t => simp at h
  | succ n ih =>
    cases w with
    | nil => simp [round]
    | cons a t =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨a, full a, List.mem_map.mpr
        ⟨t, ih t (Nat.le_of_succ_le_succ h), rfl⟩⟩

/-- The decoder returns the whole dependent certificate as one value.
A per-code stopping time suffices for a finite common deadline. -/
theorem complete_round (alphabet : List A) (full : ∀ a, a ∈ alphabet)
    (decode : List A → Option C) (stops : List A → ℕ → Prop)
    (total : ∀ u, ∃ t, stops u t)
    (w : List A) (c : C) (hw : decode w = some c) :
    c ∈ (round alphabet w.length).filterMap decode ∧
    ∃ T : ℕ, ∀ u ∈ round alphabet w.length, ∃ t ≤ T, stops u t := by
  refine ⟨List.mem_filterMap.mpr ⟨w, reaches alphabet full w _ le_rfl, hw⟩, ?_⟩
  suffices aux : ∀ l : List (List A), ∃ T : ℕ, ∀ u ∈ l, ∃ t ≤ T, stops u t from aux _
  intro l
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨s, hs⟩ := total a
    refine ⟨max s T, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hm
    · exact ⟨s, le_max_left _ _, hs⟩
    · obtain ⟨t, ht, h⟩ := hT u hm
      exact ⟨t, ht.trans (le_max_right _ _), h⟩

end Q473Plus.Effect.Search979
