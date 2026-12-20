import SearchSubfields
import SearchNumberAtlas
import SearchPrime
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 3000000
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (solvers : primeSolverReference)
  (ι : AlgebraicClosure K →ₐ[K] Ω)
  (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)
noncomputable def subfieldAtlas
    (L : {F : IntermediateField K (AlgebraicClosure K) // FiniteDimensional K F}) :
    AtlasField K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver := by
  letI : FiniteDimensional K L.val := L.property
  letI : NumberField L.val := NumberField.of_module_finite K L.val
  exact (atlasRealized solvers L.val (ι.comp L.val.val) (empty L.val)).val

include ι empty in
theorem subfield_schedule :
    ∃ D : ℕ → AtlasField K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver,
      ∀ L, ∃ i, D i = subfieldAtlas solvers ι empty L := by
  obtain ⟨e,h⟩ := enumerate_subfields K
  refine ⟨fun i => subfieldAtlas solvers ι empty (e i),fun L => ?_⟩
  obtain ⟨i,rfl⟩ := h L
  exact ⟨i,rfl⟩

#print axioms subfield_schedule
end Q473Plus.Effect.FiniteProof
