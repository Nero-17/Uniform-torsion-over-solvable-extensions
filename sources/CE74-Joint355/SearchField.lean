import SearchPrime
import Q473Plus.Effect.FieldOfBasis
import Q473Plus.Effect.FiniteRelations

namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 2500000
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (solvers : primeSolverReference)
  (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [NumberField L]
  (ι : L →ₐ[K] Ω) (solve : Query L Empty → Bool)
  (correct : letI : Algebra L Ω := ι.toRingHom.toAlgebra
             ∀ q, solve q = true ↔ Query.holds id q (Empty.elim : Empty → Ω))
  (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)

noncomputable def numberAtlas :
    {D : AtlasField K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver //
      (∃ h : D.L = L, ∀ x : D.L, D.omegaL.algebraMap x = ι (cast h x)) ∧
      ∀ k : K, D.omegaL.algebraMap (D.extensions.algebraMap k) = algebraMap K Ω k} := by
  classical
  letI : Algebra L Ω := ι.toRingHom.toAlgebra
  letI : Countable L := Function.Injective.countable (NumberField.integralBasis L).repr.injective
  letI : Encodable L := Encodable.ofCountable _
  let w := Module.finBasis K L
  have hw : Algebra.adjoin K (Set.range w) = ⊤ := by
    apply top_unique
    intro x _
    have h : Submodule.span K (Set.range w) ≤ (Algebra.adjoin K (Set.range w)).toSubmodule :=
      Submodule.span_le.mpr Algebra.subset_adjoin
    exact h (by rw [w.span_eq]; trivial : x ∈ Submodule.span K (Set.range w))
  let rel := finite_relations (K := K) (fun i => w i)
  let B := NumberField.RingOfIntegers.basis L
  let b := B.reindex (Fintype.equivFin _)
  exact ⟨fieldOfBasis (uniformLogMachine (uniformLogReference_of_prime solvers)) L
    w hw rel.choose rel.choose_spec b (fun i => (b i : L)) (fun _ => rfl)
    solve correct empty, ⟨rfl,fun _ => rfl⟩,ι.commutes⟩

#print axioms numberAtlas
end Q473Plus.Effect.FiniteProof
