import AtlasSectionDominantCharts19
import AtlasSection21Real
import AtlasSectionDirectNegative19
import AtlasParamPull
import CommonJointAtlas
import CommonSeededCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped TensorProduct
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem dominantSectionTest21 [Algebra K ℂ] (a : Ranked K)
    [GeometricallyIntegral a.family.t] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π]
    (seeds : ∀ j, ∃ C : SeedAtlas a j, C.chart ≫ (a.family.powers.q j ≫ a.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (refs : SchemeCitations) (ref : SimmonsTowsner (AlgebraicClosure K))

    (complexRef : SimmonsTowsner ℂ)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
 {n b : ℕ}
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [GeometricallyIrreducible π]
    (pos : 0 < topologicalKrullDim X)
    (domMap : (pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))).RationalMap X)
    [domMap.IsDominant] [domMap.IsOver (pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) π]
    (finiteCharts : ∀ (E : Fin b → List (Formula ℂ (Fin b))),
      allPatchRelations π g (Equiv.refl _) E → ∀ (c : ℕ) (z : Fin c → ℂ)
      (T : Fin b → List (Formula K (Fin b ⊕ Fin c))),
      (∀ i, (T i).map (specializeGraphParameter z) = E i) →
      ∃ (d : ℕ) (f : Fin c → Fin d) (v : Fin d → ℂ) (r p m : ℕ) (test : SectionTest21 K r p m d) (extra : Query K (Fin d)),
        v ∘ f = z ∧ Query.holds id (.both extra test.query) v ∧
      ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
        [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin d → L),
        Query.holds id (.both extra test.query) (fun i => (y i : AlgebraicClosure K)) →
        let H := fun i => (T i).map (specializeGraphParameter (y ∘ f))
        ∀ dim : ℕ, 0 < dim → topologicalKrullDim (equationTarget H) = dim →
          ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
            [IsProper (equationBase H)]
            [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
            allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
              test.Realizes H y) : HitPowerData a := by
  refine dominantSectionCharts19 a seeds refs ref complexRef empty π g pos domMap ?_
  intro E patch c z T eq
  obtain ⟨d,f,v,r,p,m,test,extra,left,ok,charts⟩ := finiteCharts E patch c z T eq
  refine ⟨d,f,v,.both extra test.query,left,ok,?_⟩
  intro L nf fin dec enc y hy H dim posdim hdim integ smooth proper closed patches
  have pass := hy
  rw [Query.holds] at pass
  obtain ⟨k,D⟩ := test.charts H y (Ω := AlgebraicClosure K) pass.2 patches
    (charts L y hy dim posdim hdim patches)
  exact ⟨r,k,D⟩
#print axioms dominantSectionTest21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

