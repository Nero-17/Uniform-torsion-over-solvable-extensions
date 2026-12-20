import CommonFieldHit
import SearchSchedule
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4500
theorem subfield_dominates
    {Ω : Type} (L : IntermediateField K (AlgebraicClosure K)) [NumberField L] [DecidableEq L] [Encodable L]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [fin : FiniteDimensional K L]
    (solvers : primeSolverReference) (ι : AlgebraicClosure K →ₐ[K] Ω)
    (empty : ∀ (M : IntermediateField K (AlgebraicClosure K)) [NumberField M] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of M)), emptyLogReference π)
    {c m b : ℕ} (model : Query K (Fin c)) (z : Fin c → L)
    (H : Fin b → List (Formula L (Fin b))) (i : Fin b)
    (α : L) (field : Coeff) (rep : Payload.Represents field α) (ref : SimmonsTowsner Ω)
    (ticket : ℕ) (pass : equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (F : List (Formula K (Fin m ⊕ Fin c))) (G : Fin b → Formula K (Fin m ⊕ Fin c))
    (accept : fieldDecision decideAtlas α field rep (closeParams z (regularGraph model (basicPatch E w) (vanishes E)
      (vanishes F) (graphEqs G))) = true)
    (same : H i = E.map (specializeGraphParameter z)) (hi : i ∈ liveIndices H)
    [IsReduced (affineEquations (F.map (specializeGraphParameter z)))]
    (j : Spec (CommRingCat.of (affineEquations (F.map (specializeGraphParameter z)))) ⟶ pullback (a.family.powers.q n ≫ a.family.t) (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [IsOpenImmersion j]
    (sourceBase : j ≫ pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K L))) = Spec.map (CommRingCat.ofHom (algebraMap L (affineEquations (F.map (specializeGraphParameter z))))))
    [Nonempty (Spec (CommRingCat.of (affineEquations (F.map (specializeGraphParameter z)))))]
    [IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t) (Spec.map (CommRingCat.ofHom (algebraMap K L))))]
    (geom : GeometricallyIrreducible (equationBase H))
    {dim : ℕ} (hd : 0 < dim) (dimension : topologicalKrullDim (equationTarget H) = dim)
    (general : ∀ [inst : IsIntegral (equationTarget H)], ∃ D, fixedCanonical (equationBase H) D ∧ ratioDimension (equationBase H) D = dim) :
    (subfieldAtlas solvers ι empty ⟨L,fin⟩).dominates a n := by
  letI : Algebra L Ω := (ι.comp L.val).toRingHom.toAlgebra
  letI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun x =>
    ((ι.comp L.val).commutes x).symm
  unfold subfieldAtlas
  exact dominates_decided (K := K) (L := ↥L) (Ω := Ω) (a := a) (n := n) solvers (ι.comp L.val) (empty L)
    model z H i α field rep ref ticket pass E w F G accept same hi j sourceBase geom hd dimension general
#print axioms subfield_dominates
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
