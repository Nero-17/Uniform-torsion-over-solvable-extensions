import SearchRules

namespace Q473Plus.Effect.FiniteProof

open scoped Classical

theorem samplePower {α : Type*} (occ : α → ℕ → Prop) (b : α) (fs : List α)
    (s : Finset ℕ) (op : List ℕ → Prop)
    (base : ¬ op [] → occ b s.card)
    (fibres : ∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x ∈ s) →
      op xs → occ (fs[xs.length]?.getD b) (s.filter (fun x => ¬ op (x :: xs))).card)
    (top : ∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x ∈ s) → ¬ op xs) :
    Represents (fun c m => m = 0 ∨ occ c m)
      (.power fs.length b (fun i => fs[i]?.getD b)) s.card := by
  refine Represents.power s (fun xs => (∀ x ∈ xs, x ∈ s) ∧ op xs) ?_ ?_ ?_
  · intro h
    exact Or.inr (base (fun ho => h ⟨by simp, ho⟩))
  · rintro xs hl ⟨hs, ho⟩
    refine ⟨s.filter (fun x => ¬ op (x :: xs)), Or.inr (fibres xs hl hs ho), ?_⟩
    intro x hx h
    refine Finset.mem_filter.mpr ⟨hx, fun he => h ⟨?_, he⟩⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hs y hy
  · intro xs hl hs h
    exact top xs hl hs h.2

#print axioms samplePower
end Q473Plus.Effect.FiniteProof
