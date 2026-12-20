import Mathlib

namespace Q473Plus.Cad

/-- Compatible systems of subgroups in consecutive finite quotients. -/
def periodLevels {G : ℕ → Type} [∀ n, Group (G n)]
    (π : ∀ n, G (n+1) →* G n) : Set (∀ n, Subgroup (G n)) :=
  {x | ∀ n, (x (n+1)).map (π n) = x n}

/-- A finite list of actual levels with good targets suffices. The bound
accounts for the isolated finite-index systems, including the possibility
that every system is isolated. -/
theorem periodFiniteTargets {G : ℕ → Type} [∀ n, Group (G n)]
    [∀ n, Finite (G n)] (π : ∀ n, G (n+1) →* G n)
    (idx : (∀ n, Subgroup (G n)) → ℕ)
    (good : ∀ n, Subgroup (G n) → Prop)
    (isolated : ∀ x ∈ periodLevels π, idx x ≠ 0 →
      ∃ n, ∀ y ∈ periodLevels π, y n = x n → y = x)
    (target : ∀ x ∈ periodLevels π, idx x = 0 → ∃ n, good n (x n)) :
    ∃ (C : ℕ) (L : Finset (Σ n, Subgroup (G n))),
      (∀ a ∈ L, good a.1 a.2) ∧
      ∀ y ∈ periodLevels π, C < idx y → ∃ a ∈ L, y a.1 ≤ a.2 := by
  classical
  letI : ∀ n, TopologicalSpace (Subgroup (G n)) := fun _ => ⊥
  letI : ∀ n, DiscreteTopology (Subgroup (G n)) := fun _ => ⟨rfl⟩
  have closed : IsClosed (periodLevels π) := by
    have he : periodLevels π = ⋂ n : ℕ,
        {x : ∀ i, Subgroup (G i) | (x (n+1)).map (π n) = x n} := by
      ext x
      simp only [periodLevels, Set.mem_setOf_eq, Set.mem_iInter]
    rw [he]
    apply isClosed_iInter
    intro n
    exact isClosed_eq ((continuous_of_discreteTopology
      (f := fun H : Subgroup (G (n+1)) => H.map (π n))).comp
        (continuous_apply (n+1))) (continuous_apply n)
  have localCover : ∀ x : ↥(periodLevels π), ∃ n,
      good n (x.val n) ∨ ∀ y ∈ periodLevels π, y n = x.val n → y = x.val := by
    intro x
    by_cases h : idx x.val = 0
    · obtain ⟨n, hn⟩ := target x.val x.property h
      exact ⟨n, Or.inl hn⟩
    · obtain ⟨n, hn⟩ := isolated x.val x.property h
      exact ⟨n, Or.inr hn⟩
  choose n hn using localCover
  let U := fun x : ↥(periodLevels π) =>
    {y : ∀ i, Subgroup (G i) | y (n x) = x.val (n x)}
  have ho : ∀ x, IsOpen (U x) := by
    intro x
    have ev : Continuous (fun y : ∀ i, Subgroup (G i) => y (n x)) :=
      continuous_apply (n x)
    exact (isOpen_discrete ({x.val (n x)} : Set (Subgroup (G (n x))))).preimage ev
  have hc : periodLevels π ⊆ ⋃ x, U x := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩, rfl⟩
  obtain ⟨s, hs⟩ := closed.isCompact.elim_finite_subcover U ho hc
  let level : ↥(periodLevels π) → Σ i, Subgroup (G i) :=
    fun x => ⟨n x, x.val (n x)⟩
  refine ⟨s.sup (fun x => idx x.val),
    (s.image level).filter (fun a => good a.1 a.2), ?_, ?_⟩
  · exact fun _ ha => (Finset.mem_filter.mp ha).2
  intro y hy hlarge
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hxs, he⟩ := Set.mem_iUnion.mp hx
  change y (n x) = x.val (n x) at he
  rcases hn x with h | h
  · exact ⟨level x, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hxs,rfl⟩,h⟩,
      le_of_eq he⟩
  · have eq := h y hy he
    rw [eq] at hlarge
    exact False.elim ((not_lt_of_ge (Finset.le_sup (f := fun z => idx z.val) hxs)) hlarge)

end Q473Plus.Cad
