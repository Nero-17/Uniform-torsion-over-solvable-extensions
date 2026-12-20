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

theorem dominantSectionValues22 [Algebra K ℂ] (a : Ranked K)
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
        (R : Fin r → Type) (ring : ∀ i, CommRing (R i)),
      letI := ring
      ∃ (_ : ∀ i, IsDomain (R i)) (alg : ∀ i, Algebra ℂ (R i)),
      letI := alg
      ∃ (x : ∀ i, Fin p → R i) (G : Fin r → List (Formula K (Fin p ⊕ Fin q)))
        (l : Fin r → Fin m → Fin p)
        (base : ∀ i, Module.Basis (Fin m) (R i) (KaehlerDifferential ℂ (R i)))
        (P Q W : Fin r → Formula K (Fin p ⊕ Fin q)),
      w ∘ ι = z ∧
      (∀ i, Algebra.adjoin ℂ (Set.range (x i)) = ⊤) ∧
      (∀ i, relations (x i) ((G i).map (specializeGraphParameter w))) ∧
      (∀ i k, base i k = KaehlerDifferential.D ℂ (R i) (x i (l i k))) ∧
      (∀ i, chartExpression (x i) (specializeGraphParameter w (Q i)) *
        chartExpression (x i) (specializeGraphParameter w (W i)) = 1) ∧
      (∀ i, chartExpression (x i) (specializeGraphParameter w (P i)) ≠ 0) ∧
      ∀ (d : ℕ) (u : Fin d → ℂ) (test : SectionTest21 K r p m (q+d)),
      test.E = (fun i => (G i).map (fun p => p.relabel (Sum.map id (Fin.castAdd d)))) →
      test.P = (fun i => (P i).relabel (Sum.map id (Fin.castAdd d))) →
      test.Q = (fun i => (Q i).relabel (Sum.map id (Fin.castAdd d))) →
      test.W = (fun i => (W i).relabel (Sum.map id (Fin.castAdd d))) →
      test.f = l → Query.holds id test.query (Fin.append w u) →
      ∃ (code : CrossCode22 K r p (q+d)) (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin (q+d))) (extra : Query K (Fin (q+d))), Query.holds id (.both (.both extra (detQuery22 (test.E code.i) (test.V code.i) S N code.T code.D)) (code.query test)) (Fin.append w u) ∧
      ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
        [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin (q+d) → L),
        Query.holds id (.both (.both (.both extra (detQuery22 (test.E code.i) (test.V code.i) S N code.T code.D)) (code.query test)) test.query) (fun i => (y i : AlgebraicClosure K)) →
        let H := fun i => (T i).map (specializeGraphParameter (y ∘ (Fin.castAdd d ∘ ι)))
        ∀ dim : ℕ, 0 < dim → topologicalKrullDim (equationTarget H) = dim →
          ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
            [IsProper (equationBase H)]
            [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
            allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
              code.Values test S N H y) : HitPowerData a := by
  refine dominantSectionFractions22 a seeds refs ref complexRef empty π g pos domMap ?_
  intro E patch c z T eq
  obtain ⟨q,ι,w,r,p,m,R,ring,dom,alg,x,G,l,base,P,Q,W,left,full,rel,coord,unit,nz,real⟩ :=
    finiteCharts E patch c z T eq
  refine ⟨q,ι,w,r,p,m,R,ring,dom,alg,x,G,l,base,P,Q,W,left,full,rel,coord,unit,nz,?_⟩
  intro d u test hE hP hQ hW hf pass
  obtain ⟨code,S,N,extra,ok,charts⟩ := real d u test hE hP hQ hW hf pass
  refine ⟨code,.both extra (detQuery22 (test.E code.i) (test.V code.i) S N code.T code.D),ok,?_⟩
  intro L nf fin dec enc y hy H dim posdim hdim integ smooth proper closed patches
  have good := hy
  rw [Query.holds] at good
  have pair := good.1
  rw [Query.holds] at pair
  have both := pair.1
  rw [Query.holds] at both
  exact code.toFractions test S N H y (Ω := AlgebraicClosure K) both.2
    (charts L y hy dim posdim hdim patches)
#print axioms dominantSectionValues22
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
