import Mathlib

namespace Q473.IntegralSplit327

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- S is the set of integral differences, p the projection onto W.
The D projection is x - p x and the fixed lattice A lies in D. -/
theorem split_differences (S : Set V) (A : Submodule R V) (p : V →ₗ[R] V)
    (hD : ∀ x ∈ A, p x = 0)
    (hproj : ∀ x ∈ Submodule.span R S, x - p x ∈ A)
    (hsub : A ≤ Submodule.span R S) :
    Submodule.span R S = A ⊔ Submodule.span R (p '' S) ∧
    Disjoint A (Submodule.span R (p '' S)) ∧
    (p = 0 → Submodule.span R S = A) := by
  rw [← Submodule.map_span]
  let N := Submodule.span R S
  have hp (x : V) (hx : x ∈ N) : p x ∈ N := by
    have h := N.sub_mem hx (hsub (hproj x hx))
    simpa only [sub_sub_cancel] using h
  refine ⟨le_antisymm ?_ (sup_le hsub ?_), ?_, ?_⟩
  · intro x hx
    exact Submodule.mem_sup.mpr
      ⟨x - p x, hproj x hx, p x, ⟨x, hx, rfl⟩, sub_add_cancel _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hp x hx
  · apply disjoint_iff.mpr
    apply le_bot_iff.mp
    intro y hy
    change y ∈ A ∧ y ∈ N.map p at hy
    obtain ⟨x, hx, hxy⟩ := hy.2
    have h := hD _ (hproj x hx)
    rw [map_sub, hxy, hD y hy.1, sub_zero] at h
    rw [h]
    exact (⊥ : Submodule R V).zero_mem
  · intro hz
    apply le_antisymm _ hsub
    intro x hx
    simpa [hz] using hproj x hx

/-- For an invariant splitting, the projected generators are precisely
the differences of the projected lattice. -/
theorem projected_generators {I : Type*} (g : I → V →ₗ[R] V)
    (p : V →ₗ[R] V) (L : Submodule R V)
    (comm : ∀ i x, p (g i x) = g i (p x)) :
    p '' {y | ∃ i x, x ∈ L ∧ g i x - x = y} =
      {y | ∃ i x, x ∈ L.map p ∧ g i x - x = y} := by
  ext y
  constructor
  · rintro ⟨_, ⟨i, x, hx, rfl⟩, rfl⟩
    exact ⟨i, p x, ⟨x, hx, rfl⟩, by rw [map_sub, comm]⟩
  · rintro ⟨i, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨g i x - x, ⟨i, x, hx, rfl⟩, by rw [map_sub, comm]⟩

end Q473.IntegralSplit327
