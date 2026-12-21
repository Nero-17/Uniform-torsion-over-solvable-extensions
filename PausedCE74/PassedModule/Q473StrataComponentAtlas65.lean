import AtlasBaseOpen

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry

theorem componentAtlas65 (X : Scheme.{0})
    (S : Finset (Set ↥X)) (specs : ∀ C ∈ S, IsIrreducible C ∧ IsClosed C)
    (U : {C // C ∈ S} → TopologicalSpace.Opens ↥X) :
    AtlasFiniteSet (X := X) {x : X | ∃ C : {C // C ∈ S}, x ∈ U C ∧ x ∈ C.val} := by
  classical
  exact ⟨{C // C ∈ S}, inferInstance, U,
    fun C => ⟨C.val, (specs C.val C.property).2⟩, fun _ => Iff.rfl⟩

#print axioms componentAtlas65
end Q473Plus.Effect.Payload.GeometricFamily.Ranked