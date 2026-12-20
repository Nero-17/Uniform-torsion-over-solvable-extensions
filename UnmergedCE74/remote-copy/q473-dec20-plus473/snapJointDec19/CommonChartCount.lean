import AtlasSectionHit
import AtlasFiniteProjectiveTarget
import CommonSmoothDominant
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

inductive DominantChartInput [Algebra K ℂ] (a : Ranked K) : Prop where
  | model {n b : ℕ}
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)] [Smooth π]
    (pos : 0 < topologicalKrullDim X)
    (f : (pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))).RationalMap X)
    [f.IsDominant] [f.IsOver (pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) π]
    (certificate : ∀ (E : Fin b → List (Formula ℂ (Fin b))),
      allPatchRelations π g (Equiv.refl _) E → ∀ (c : ℕ) (z : Fin c → ℂ)
      (T : Fin b → List (Formula K (Fin b ⊕ Fin c))),
      (∀ i, (T i).map (specializeGraphParameter z) = E i) →
      ∃ (p q m r : ℕ) (u : Fin p → ℂ) (w : Fin q → ℂ) (k : Fin b)
        (N : Formula K (Fin b ⊕ Fin (c+(p+q))))
        (F : Fin r → List (Formula K (Fin m ⊕ Fin (c+(p+q)))))
        (l s i j : Fin r → Fin m) (extra : Query K (Fin (c+(p+q)))),
        Query.holds id extra (Fin.append z (Fin.append u w)) ∧
        Query.holds id (sectionPointQuery
          ((T k).map (fun a => a.relabel (Sum.map id (Fin.castAdd (p+q))))) N)
          (Fin.append z (Fin.append u w)) ∧
        (∀ a, Query.holds id (sectionGlueParam (F a) (l a) (s a) (i a) (j a))
          (Fin.append z (Fin.append u w))) ∧
        ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
          [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin (c+(p+q)) → L),
          let H := fun a => (T a).map (specializeGraphParameter (y ∘ Fin.castAdd (p+q)))
          Query.holds id extra (fun a => (y a : AlgebraicClosure K)) →
          ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
            [IsProper (equationBase H)]
            [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
            allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
            Nonempty (SectionClosureData H y k N F l s i j)) : DominantChartInput a

theorem dominantChartHit [Algebra K ℂ] (a : Ranked K)
    [GeometricallyIntegral a.family.t] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π]
    (seeds : ∀ j, ∃ C : SeedAtlas a j, C.chart ≫ (a.family.powers.q j ≫ a.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (refs : SchemeCitations) (ref : SimmonsTowsner (AlgebraicClosure K))

    (complexRef : SimmonsTowsner ℂ)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (src : DominantChartInput a) : HitPowerData a := by
  classical
  cases src with
  | @model n b X integ π g closed smooth pos f dom compat sections =>
    haveI := projective_proper π g
    haveI := complexIntegralGI π
    obtain ⟨C,base⟩ := seeds n
    obtain ⟨j⟩ := has_live g
    choose E patch using fun i : Fin b => by
      letI := (baseRing π (g ⁻¹ᵁ coordOpen i)).toAlgebra
      exact Payload.finite_relations (K := ℂ) (fun l : Fin b => g.app _ (coordRatio l i))
    have hp : allPatchRelations π g (Equiv.refl _) E := patch
    refine jointOpenHit π g E hp j pos C.E C base C.x C.full C.rel f refs ref complexRef empty ?_
    intro c z T eq
    obtain ⟨p,q,m,r,u,w,k,N,F,l,s,i,j,extra,ok,hn,hg,charts⟩ := sections E hp c z T eq
    exact section_model_of_charts z u w T k N F l s i j extra ok hn hg charts
#print axioms dominantChartHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Ranked
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof Atlas Atlas.Query
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.ringR Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.SeedAtlas.alg
theorem smoothChartCount {R I : Type} [Field R] [NumberField R] [Algebra R ℂ] [Encodable R] [DecidableEq R]
    [Fintype I] {J : I → Type} [∀ i, Finite (J i)]
    (A : ∀ i, Set (MvPolynomial (J i) R)) (D : ℕ)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {K : Type} [Field K] [Algebra ℂ K]
      (ι : R →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' A i) K),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (ref : SimmonsTowsner (AlgebraicClosure R))
    (complexRef : SimmonsTowsner ℂ)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (charts : ∀ (d : Ranked R) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      Smooth d.family.t → GeometricallyIntegral d.family.t → 0 < m → (∃ b, d.family.valid b) →
      ChildTags.DominantChartInput d) :
    ∃ b : I → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ D → Tree (cutRanked (A i) e) (b i e)) ∧
      ∀ (L : Type) [Field L] [Algebra R L] [FiniteDimensional R L],
        Module.finrank R L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (A i) L) → Y),
        Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) := by
  apply atlasHitCountSmoothSeed A D solvers citations ext geometry gt ref
  intro d m gi sm good ib ft st it hm valid seeds
  have src := charts d m gi sm good ib ft st it hm valid
  have smooth := sm.smooth
  exact ChildTags.dominantChartHit d seeds citations ref complexRef empty src
#print axioms smoothChartCount
end Q473Plus.Effect.Degree

