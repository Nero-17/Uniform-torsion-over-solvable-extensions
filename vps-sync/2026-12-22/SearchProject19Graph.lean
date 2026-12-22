import SearchCode

namespace Q473Plus.Effect.FiniteProof

open scoped Classical

theorem project19Sample {α Y G T : Type} (occ : α → ℕ → Prop)
    (b : α) (fs : List α) (s : Finset ℕ) (op : List ℕ → Prop)
    (bad : List ℕ → Finset ℕ) (graph : List ℕ → Y → Prop)
    (act : G → Y → Y) (target : Set Y) (exception : T → Set Y)
    (receipt : T → Prop) (t : T) (checked : receipt t)
    (sound : ∀ u, receipt u → ∀ y ∈ target, (∀ σ, act σ y = y) → y ∈ exception u)
    (base : ¬ op [] → occ b s.card)
    (step : ∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x ∈ s) →
      op xs → (∀ x, x ∈ bad xs ↔ x ∈ s ∧ ¬ op (x :: xs)) ∧
        occ (fs[xs.length]?.getD b) (bad xs).card)
    (last : ∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x ∈ s) →
      op xs → (∃! y, graph xs y) ∧
        (∀ y, graph xs y → y ∈ target ∧ y ∉ exception t) ∧
        (∀ σ y, graph xs y → graph xs (act σ y))) :
    sampleCheck occ s.card (.project b fs) := by
  refine ⟨s, op, rfl, base, ?_, ?_⟩
  · intro xs hlen hs ho
    obtain ⟨he, hc⟩ := step xs hlen hs ho
    have eq : bad xs = s.filter (fun x => ¬ op (x :: xs)) := by
      ext x
      rw [Finset.mem_filter, he x]
    rw [← eq]
    exact hc
  · intro xs hlen hs ho
    obtain ⟨⟨y, hy, uniq⟩, image, stable⟩ := last xs hlen hs ho
    exact (image y hy).2 (sound t checked y (image y hy).1
      (fun σ => uniq _ (stable σ y hy)))

#print axioms project19Sample
end Q473Plus.Effect.FiniteProof
