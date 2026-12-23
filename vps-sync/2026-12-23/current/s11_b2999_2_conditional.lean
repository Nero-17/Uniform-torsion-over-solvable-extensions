import Mathlib

namespace Q473.CE74.KrullSchmidt2999

/-- L indexes equivariant isomorphism classes and I indecomposable classes.
The relation split records the invariant complement as its third argument.
The decomposition and uniqueness data are the Krull--Schmidt interface
for the semiperfect case. -/
theorem finite_summands {L I : Type*} (large : Finset L)
    (split : L → L → L → Prop) (assemble : Multiset I → L)
    (parts : L → Multiset I)
    (decomp : ∀ x, assemble (parts x) = x)
    (join : ∀ z x y, split z x y → assemble (parts x + parts y) = z)
    (unique : ∀ m n, assemble m = assemble n → m = n) :
    (∀ z ∈ large, ∀ x y, split z x y →
      parts x ≤ parts z ∧ parts y ≤ parts z) ∧
    {x : L | ∃ z ∈ large, ∃ y, split z x y}.Finite := by
  classical
  have sub (z x y : L) (h : split z x y) :
      parts x ≤ parts z ∧ parts y ≤ parts z := by
    have eq : parts x + parts y = parts z :=
      unique _ _ ((join z x y h).trans (decomp z).symm)
    rw [← eq]
    exact ⟨le_iff_exists_add.mpr ⟨_, rfl⟩, le_iff_exists_add.mpr ⟨parts x, add_comm _ _⟩⟩
  refine ⟨fun z _ x y h => sub z x y h, ?_⟩
  let candidates : Finset L := large.biUnion fun z =>
    (parts z).powerset.toFinset.image assemble
  apply candidates.finite_toSet.subset
  rintro x ⟨z, hz, y, h⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨z, hz, Finset.mem_image.mpr ⟨parts x, ?_, decomp x⟩⟩
  exact Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr (sub z x y h).1)

end Q473.CE74.KrullSchmidt2999
