import SearchLift19Graph

namespace Q473Plus.Effect.FiniteProof.Lift19

theorem graph_tests_iff {Y : Type} (s : Finset ℕ) (D : ℕ)
    (L : Y → Prop) (G child : ℕ → Y → Prop) :
    ((¬ ∃ f : Fin (D+1) → Y, Function.Injective f ∧ ∀ i, L (f i)) ∧
      (¬ ∃ x ∈ s, ¬ ∃ y, G x y) ∧
      (¬ ∃ x ∈ s, ∃ y z, G x y ∧ G x z ∧ y ≠ z) ∧
      (¬ ∃ x ∈ s, ∃ y, G x y ∧ ¬ (L y ∧ child x y))) ↔
    ((Finite {y // L y} ∧ Nat.card {y // L y} ≤ D) ∧
      (∀ x ∈ s, ∃! y, G x y) ∧
      (∀ x ∈ s, ∀ y, G x y → L y ∧ child x y)) := by
  classical
  rw [lifts_card L D]
  constructor
  · rintro ⟨h, ht, hu, hv⟩
    refine ⟨h, ?_, ?_⟩
    · intro x hx
      obtain ⟨y,hy⟩ : ∃ y, G x y := by
        by_contra hn
        exact ht ⟨x,hx,hn⟩
      refine ⟨y,hy,fun z hz => ?_⟩
      by_contra hn
      exact hu ⟨x,hx,z,y,hz,hy,hn⟩
    · intro x hx y hy
      by_contra hn
      exact hv ⟨x,hx,y,hy,hn⟩
  · rintro ⟨h,hu,hv⟩
    refine ⟨h, ?_, ?_, ?_⟩
    · rintro ⟨x,hx,hn⟩
      exact hn (hu x hx).exists
    · rintro ⟨x,hx,y,z,hy,hz,hn⟩
      exact hn ((hu x hx).unique hy hz)
    · rintro ⟨x,hx,y,hy,hn⟩
      exact hn (hv x hx y hy)

#print axioms graph_tests_iff
end Q473Plus.Effect.FiniteProof.Lift19
