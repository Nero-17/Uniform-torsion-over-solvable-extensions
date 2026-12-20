import SearchBasic
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 3000000
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (solvers : primeSolverReference)
  (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [NumberField L]
  (ι : L →ₐ[K] Ω)
  (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)

noncomputable def atlasRealized :
    {D : AtlasField K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver //
      (∃ h : D.L = L, ∀ x : D.L, D.omegaL.algebraMap x = ι (cast h x)) ∧
      ∀ k : K, D.omegaL.algebraMap (D.extensions.algebraMap k) = algebraMap K Ω k} := by
  classical
  letI : Algebra L Ω := ι.toRingHom.toAlgebra
  letI : Countable L := Function.Injective.countable (NumberField.integralBasis L).repr.injective
  letI : Encodable L := Encodable.ofCountable _
  let B := NumberField.RingOfIntegers.basis L
  let b := B.reindex (Fintype.equivFin _)
  let p := fieldPresentation (fun i => (b i : L)) b (fun _ => rfl)
  exact numberAtlas solvers L ι (fieldDecision decideAtlas p.1 p.2.val p.2.property)
    (fieldDecision_correct decideAtlas p.1 p.2.val p.2.property decideAtlas_correct) empty

#print axioms atlasRealized
end Q473Plus.Effect.FiniteProof
