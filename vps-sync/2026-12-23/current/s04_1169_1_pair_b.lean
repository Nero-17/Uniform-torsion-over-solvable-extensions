import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Q473.CE74

/-- The hyperplane locus is the complement of the union of the chart
nonvanishing loci. Use the same test scheme for every component. -/
theorem componentTest1169 {X : Scheme.{0}} {ι : Type}
    (U : ι → X.Opens) (s : ∀ j, Γ(X, U j))
    (avoid : ∀ C ∈ irreducibleComponents X,
      ¬ C ⊆ (⋃ j, (X.basicOpen (s j) : Set X))ᶜ) :
    ∃ (T : Scheme.{0}) (l : T ⟶ X),
      ∀ C ∈ irreducibleComponents X, ∃ z : T, l z ∈ C ∧
        ∃ j, z ∈ l ⁻¹ᵁ X.basicOpen (s j) := by
  refine ⟨X, 𝟙 X, ?_⟩
  intro C hC
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp (avoid C hC)
  have hu : x ∈ ⋃ j, (X.basicOpen (s j) : Set X) := Classical.byContradiction hn
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
  exact ⟨x, hx, j, hj⟩

end Q473.CE74

#print axioms Q473.CE74.componentTest1169
