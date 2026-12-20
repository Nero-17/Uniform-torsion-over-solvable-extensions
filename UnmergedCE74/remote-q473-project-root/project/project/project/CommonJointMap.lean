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
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem jointMapHit [Algebra K ℂ] {a : Ranked K} {n b m : ℕ}
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [GeometricallyIrreducible π]
    (E : Fin b → List (Formula ℂ (Fin b)))
    (patch : allPatchRelations π g (Equiv.refl _) E) (j : live g)
    (pos : 0 < topologicalKrullDim X)
    (P : List (Formula K (Fin m)))
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : relations x P)
    [GeometricallyIntegral a.family.t] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π]
    (k : Spec (CommRingCat.of (affineEquations (E j.val))) ⟶ X)
    [IsOpenImmersion k]
    (baseT : k ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (affineEquations (E j.val)))))
    (f : (pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))).RationalMap X)
    [f.IsDominant] [f.IsOver (pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) π]
    (refs : SchemeCitations) (ref : SimmonsTowsner (AlgebraicClosure K))

    (complexRef : SimmonsTowsner ℂ)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (sectionData : ∀ (c : ℕ) (z : Fin c → ℂ)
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
    HitPowerData a := by
  classical
  haveI := markedPair_domain π g j (E j.val) (patch j.val)
  haveI := sourceTensorDomain C base ℂ
  haveI := sourceIntegral a n ℂ
  let A := C.R ⊗[K] ℂ
  letI alg : Algebra ℂ (FractionRing A) :=
    ((algebraMap A (FractionRing A)).comp (algebraMap ℂ A)).toAlgebra
  letI : SMul ℂ (FractionRing A) := alg.toSMul
  letI : IsScalarTower ℂ A (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := A) (A := FractionRing A) fun _ => rfl
  obtain ⟨σ,inj⟩ := sourceDominance (F := FractionRing A) C base π k baseT f
  exact jointFullHit π g E patch j pos P
    (fun i => x i ⊗ₜ[K] (1 : ℂ)) (tensor_base_generates ℂ x hx)
    (tensor_base_relations ℂ x hx P hp) σ inj C base x hx hp refs ref complexRef empty sectionData
#print axioms jointMapHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
