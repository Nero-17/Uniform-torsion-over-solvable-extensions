import AtlasSection29Rel25PivotHit
import AtlasSection27Hit
import AtlasSection27Geo
import AtlasSection25Pair
import AtlasSection25PivotRaw
import AtlasSection24Hit
import AtlasSection25Raw
import AtlasSection22ValuesHit
import AtlasSection22FractionHit
import AtlasSection22Values
import AtlasSection22Hit
import AtlasSection22Fractions
import AtlasSection21All
import AtlasSection22Code
import AtlasSection21Coordinates
import AtlasSection21Prepared
import AtlasSection21Hit
import AtlasSection21ModelExact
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

theorem dominantSectionGeoRel29 [Algebra K ℂ] (a : Ranked K)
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
      ∃ (q : ℕ) (ι : Fin c → Fin q) (w : Fin q → ℂ) (r p m : ℕ)
        (test : SectionTest21 K r p m q) (code : CrossCode22 K r p q)
        (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin q)) (A : Fin r → Fin p → Formula K (Fin p ⊕ Fin q)) (B : Fin r → Formula K (Fin p ⊕ Fin q)) (U V : Fin r → Formula K (Fin p ⊕ Fin q)) (t : Transition27 K r p q) (extra : Query K (Fin q)),
        let ask := t.ask (test.E code.i) A B U V
        let pivot := pivotQuery25 (test.E code.i) code.H U V code.D
        let P := fun j => fractionQuery23 (test.E code.i) (A j) (B j) (test.P j) (code.P j) code.D
        let Q := fun j => fractionQuery23 (test.E code.i) (A j) (B j) (test.Q j) (code.Q j) code.D
        w ∘ ι = z ∧ Query.holds id extra w ∧ (∀ j, Query.holds id (ask j) w) ∧ Query.holds id pivot w ∧ (∀ j, Query.holds id (P j) w) ∧ (∀ j, Query.holds id (Q j) w) ∧
        Query.holds id (detQuery22 (test.E code.i) (test.V code.i) S N code.T code.D) w ∧
        Query.holds id (code.query test) w ∧ Query.holds id test.query w ∧
      ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
        [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin q → L),
        Query.holds id (.both (.both (.both (appendQueries25 (appendQueries25 (.both (appendQueries25 extra r ask) pivot) r P) r Q) (detQuery22 (test.E code.i) (test.V code.i) S N code.T code.D)) (code.query test)) test.query) (fun i => (y i : AlgebraicClosure K)) →
        let H := fun i => (T i).map (specializeGraphParameter (y ∘ ι))
        ∀ dim : ℕ, 0 < dim → topologicalKrullDim (equationTarget H) = dim →
          ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
            [IsProper (equationBase H)]
            [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
            allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
              code.GeoRelative29 test S N H y A B U V t) : HitPowerData a := by
  refine dominantSectionPivotRel29 a seeds refs ref complexRef empty π g pos domMap ?_
  intro E patch c z T eq
  obtain ⟨q,ι,w,r,p,m,test,code,S,N,A,B,U,V,t,extra,left,ok,check,hv,hP,hQ,det,cr,pass,charts⟩ :=
    finiteCharts E patch c z T eq
  let ask := t.ask (test.E code.i) A B U V
  refine ⟨q,ι,w,r,p,m,test,code,S,N,A,B,U,V,appendQueries25 extra r ask,left,?_,hv,hP,hQ,det,cr,pass,?_⟩
  · rw [appendQueries25_iff]
    exact ⟨ok,check⟩
  intro L nf fin dec enc y hy H dim posdim hdim integ smooth proper closed patches
  have raw := charts L y hy dim posdim hdim patches
  rw [Query.holds] at hy
  have pair := hy.1
  rw [Query.holds] at pair
  have both := pair.1
  rw [Query.holds] at both
  have h := both.1
  rw [appendQueries25_iff, appendQueries25_iff] at h
  have base := h.1.1
  rw [Query.holds] at base
  have geo := base.1
  rw [appendQueries25_iff] at geo
  exact code.toPivotRelative29 test S N H y A B U V t (Ω := AlgebraicClosure K) geo.2 raw
#print axioms dominantSectionGeoRel29
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

