import Mathlib

namespace Q473Plus.Cad

/-- A neighbourhood of the identity contains an entire kernel of the tower.
Take the largest index in a finite cover of its compact complement. -/
theorem periodSmall {Δ : Type*} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)]
    [∀ n, TopologicalSpace (G n)] [∀ n, DiscreteTopology (G n)]
    (π : ∀ n, G (n+1) →* G n) (q : ∀ n, Δ →* G n)
    (compat : ∀ n g, π n (q (n+1) g) = q n g)
    (cont : ∀ n, Continuous (q n))
    (sep : ∀ x y : Δ, (∀ n, q n x = q n y) → x = y)
    (U : Set Δ) (ho : IsOpen U) (hu : (1 : Δ) ∈ U) :
    ∃ n, ((q n).ker : Set Δ) ⊆ U := by
  classical
  let V := fun n : ℕ => {x : Δ | q n x = 1}ᶜ
  have opened : ∀ n, IsOpen (V n) := by
    intro n
    have closed : IsClosed ({1} : Set (G n)) := isClosed_singleton
    exact (closed.preimage (cont n)).isOpen_compl
  have cover : Uᶜ ⊆ ⋃ n, V n := by
    intro x hx
    by_contra hn
    have eq : x = 1 := by
      apply sep
      intro n
      rw [map_one]
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨n, h⟩)
    exact hx (eq.symm ▸ hu)
  obtain ⟨s, hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover V opened cover
  refine ⟨s.sup id, ?_⟩
  intro x hx
  change q (s.sup id) x = 1 at hx
  by_contra hn
  obtain ⟨n, h⟩ := Set.mem_iUnion.mp (hs hn)
  obtain ⟨hns, hne⟩ := Set.mem_iUnion.mp h
  have lower : ∀ m : ℕ, n ≤ m → q m x = 1 → q n x = 1 := by
    intro m hnm
    induction hnm with
    | refl => exact fun e => e
    | @step m _ ih =>
      intro e
      apply ih
      rw [← compat m x, e, map_one]
  exact hne (lower (s.sup id) (Finset.le_sup (f := id) hns) hx)

end Q473Plus.Cad
