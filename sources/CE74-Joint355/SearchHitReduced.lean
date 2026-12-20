import SearchBranchClose
import SearchGraphNonempty
import CommonHitData
import CommonSourceReduced
import CommonTupleGen
import Q473Plus.Effect.FiniteRelations
import CommonCheckedDescent
import CommonDecided
import AtlasRecursiveGeometry
open scoped TensorProduct
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {a : Ranked K} {n c m b : ℕ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 5200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option backward.isDefEq.respectTransparency false
theorem checkedSource_reduced
    {L : Type} [Field L] [NumberField L] [DecidableEq L] [Algebra K L] [FiniteDimensional K L]
    (z : Fin c → L)
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hy : Algebra.adjoin K (Set.range z) = ⊤)
    (P : List (Formula K (Fin m))) (Q : List (Formula K (Fin c)))
    (hp : relations x P) (hq : relations z Q) (f : Formula K (Fin (m+c)))
    (F : List (Formula K (Fin (m+1) ⊕ Fin c))) (source : F = sourceParamTable P f) :
    IsReduced (affineEquations (F.map (specializeGraphParameter z))) := by
    rw [source,sourceParamTable_spec]
    let h := chartExpression (tensorGenerators (K:=K) x z) f
    letI := awayRightAlgebra h
    have hs := dual_principal x z hx hy P Q hp hq f h rfl
    obtain ⟨e⟩ := sourceEquationIso (refineEquations (baseEquations L P) (tensorFormula z f))
      (principalTuple h (fun i => x i ⊗ₜ[K] (1:L))) hs.2.2.1 hs.2.2.2.1
    have hr := (seed_tensor_reduced (L := L) C).2 h
    exact isReduced_of_injective e e.injective

#print axioms checkedSource_reduced
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
