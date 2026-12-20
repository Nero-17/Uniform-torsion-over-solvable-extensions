import AtlasRecursiveGeometry
import SearchRootDecision
import CommonSubfieldHit
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] AtlasField.fieldL AtlasField.numberL
set_option maxHeartbeats 2400000
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (solvers : primeSolverReference)
  (ι : AlgebraicClosure K →ₐ[K] Ω)
  (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)

theorem AtlasField.power_of_dominates
    (D : AtlasField K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver)
    {a : Ranked K} {n : ℕ} (h : D.dominates a n) : AtlasPowerMap a := by
  obtain ⟨q,X,int,t,g,cl,sm,prop,_,B,dim,can,eq,pos,big,e,_,_,Y,_,j,p,op,dom,hp⟩ := h
  exact .model n e j p t hp g (D.empty t) pos eq ⟨B,can,big⟩

theorem atlas_count_from_schedule (a : Ranked K) (ha : AtlasLocal a)
    (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked K) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → ∃ n L, (subfieldAtlas solvers ι empty L).dominates d n) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasRecursiveGeometry a ha solvers citations ext
  intro d m gi sm good ib ft pos
  obtain ⟨n,L,h⟩ := model d m gi sm good ib ft pos
  exact AtlasField.power_of_dominates solvers _ h
#print axioms atlas_count_from_schedule
end Q473Plus.Effect.FiniteProof
