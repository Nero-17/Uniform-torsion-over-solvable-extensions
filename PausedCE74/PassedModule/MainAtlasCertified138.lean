import MainJointCertified138
import CommonJointSeed
import Q473Plus.Effect.FiniteRelations
import CommonJointOpen
import Q473Plus.Effect.StageDimension
import CommonJointMap
import AtlasTargetImmersion
import CommonJointFull
import AtlasSourceIntegral
import AtlasSourceDominance
import AtlasSourceKernel
import AtlasSourceEncode
import AtlasSourceExtend
import AtlasCertifiedParam
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped TensorProduct
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem mainAtlasCertified138 [Algebra K ℂ] {a : Ranked K} {n b : ℕ}
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [GeometricallyIrreducible π]
    (pos : 0 < topologicalKrullDim X)
    [IsIntegral a.family.B]
    (hr : 0 < a.r) (hd : 0 < a.d)
    (dim : topologicalKrullDim a.family.B ≤ a.d.pred)
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.family.powers.p i ⁻¹' {b}) ≤ a.r.pred)
    [GeometricallyIntegral a.family.t] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π]
    (f : (pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))).RationalMap X)
    [f.IsDominant] [f.IsOver (pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) π]
    (ref : SimmonsTowsner (AlgebraicClosure K))

    (complexRef : SimmonsTowsner ℂ)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (sectionData : ∀ (E : Fin b → List (Formula ℂ (Fin b))),
      allPatchRelations π g (Equiv.refl _) E → ∀ (c : ℕ) (z : Fin c → ℂ)
      (T : Fin b → List (Formula K (Fin b ⊕ Fin c))),
      (∀ i, (T i).map (specializeGraphParameter z) = E i) →
      ∃ (d : ℕ) (f : Fin c → Fin d) (v : Fin d → ℂ) (model : Query K (Fin d)),
        v ∘ f = z ∧ Query.holds id model v ∧
      ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
        [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin d → L),
        Query.holds id model (fun i => (y i : AlgebraicClosure K)) →
        let H := fun i => (T i).map (specializeGraphParameter (y ∘ f))
        ∀ dim : ℕ, 0 < dim → topologicalKrullDim (equationTarget H) = dim →
          ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
            [IsProper (equationBase H)]
            [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
            allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
              NegativeSectionProof (equationBase H) dim) :
    CertifiedPowerInput a := by
  classical
  obtain ⟨j⟩ := has_live g
  choose E patch using fun i : Fin b => by
    letI := (baseRing π (g ⁻¹ᵁ coordOpen i)).toAlgebra
    exact Payload.finite_relations (K := ℂ) (fun l : Fin b => g.app _ (coordRatio l i))
  have hp : allPatchRelations π g (Equiv.refl _) E := patch
  obtain ⟨C,base⟩ := finiteDimensionSeedAtlas a n hr hd dim fib
  obtain ⟨k,op,bt⟩ := targetPatchImmersion π g E hp j
  haveI := markedPair_domain π g j (E j.val) (hp j.val)
  haveI := sourceTensorDomain C base ℂ
  haveI := sourceIntegral a n ℂ
  let A := C.R ⊗[K] ℂ
  letI alg : Algebra ℂ (FractionRing A) :=
    ((algebraMap A (FractionRing A)).comp (algebraMap ℂ A)).toAlgebra
  letI : SMul ℂ (FractionRing A) := alg.toSMul
  letI : IsScalarTower ℂ A (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := A) (A := FractionRing A) fun _ => rfl
  obtain ⟨σ,inj⟩ := sourceDominance (F := FractionRing A) C base π k bt f
  exact mainJointCertified138 π g E hp j pos C.E
    (fun i => C.x i ⊗ₜ[K] (1 : ℂ)) (tensor_base_generates ℂ C.x C.full)
    (tensor_base_relations ℂ C.x C.full C.E C.rel) σ inj C base C.x C.full C.rel
    ref complexRef empty (sectionData E hp)

#print axioms mainAtlasCertified138
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
