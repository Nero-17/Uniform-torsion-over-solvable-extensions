import Mathlib.AlgebraicGeometry.Morphisms.Immersion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q473.CountBridge

universe u

/-- A preimmersion containing the image of a reduced scheme receives the
    morphism. Its pullback is a surjective closed immersion into a reduced scheme. -/
theorem lift_of_range_subset {X Y T : Scheme.{u}} [IsReduced T]
    (a : T ⟶ X) (i : Y ⟶ X) [IsPreimmersion i] (h : Set.range a ⊆ Set.range i) :
    ∃ q : T ⟶ Y, q ≫ i = a := by
  have : Surjective (pullback.fst a i) := by
    constructor
    intro t
    change t ∈ Set.range (pullback.fst a i)
    rw [Scheme.Pullback.range_fst]
    exact h ⟨t, rfl⟩
  have : IsClosedImmersion (pullback.fst a i) :=
    IsClosedImmersion.of_isPreimmersion _ (by
      rw [AlgebraicGeometry.range_eq_univ]
      exact isClosed_univ)
  have : IsIso (pullback.fst a i) :=
    isIso_of_isClosedImmersion_of_surjective _
  refine ⟨inv (pullback.fst a i) ≫ pullback.snd a i, ?_⟩
  rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]

theorem spec_lift_of_range_subset {k : Type u} [Field k] {X Y : Scheme.{u}}
    (a : Spec (CommRingCat.of k) ⟶ X) (i : Y ⟶ X) [IsImmersion i]
    (h : Set.range a ⊆ Set.range i) :
    ∃ q : Spec (CommRingCat.of k) ⟶ Y, q ≫ i = a :=
  lift_of_range_subset a i h

end Q473.CountBridge
