import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q473.Legendre473

theorem chart_square_of_range {V C U P : Scheme.{0}}
    (j : V ⟶ C) (p : V ⟶ U) (π : C ⟶ P) (i : U ⟶ P)
    [IsOpenImmersion j] [IsOpenImmersion i]
    (comm : j ≫ π = p ≫ i)
    (pre : ∀ z : C, π z ∈ Set.range i → z ∈ Set.range j) :
    IsPullback j p π i := by
  refine IsPullback.mk' comm ?_ ?_
  · intro T a b h _
    exact (cancel_mono j).mp h
  · intro T a b h
    have sub : Set.range a ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      apply pre
      exact ⟨b z, by rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]⟩
    refine ⟨IsOpenImmersion.lift j a sub, IsOpenImmersion.lift_fac j a sub, ?_⟩
    rw [← cancel_mono i, Category.assoc, ← comm, ← Category.assoc,
      IsOpenImmersion.lift_fac, h]

end Q473.Legendre473
