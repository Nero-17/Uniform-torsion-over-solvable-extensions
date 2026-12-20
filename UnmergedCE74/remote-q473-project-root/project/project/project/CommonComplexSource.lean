import CommonPresentedHit
import CommonComplexMarked
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg


theorem complexSourceHit [Algebra K ℂ] {a : Ranked K} {n b m : ℕ}
    {I : Type} [Fintype I] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [GeometricallyIrreducible π]
    (e : Fin b ≃ I) (E : Fin b → List (Formula ℂ (Fin b)))
    (patch : allPatchRelations π g e E) (j : Fin b)
    (u w : Fin b → ℂ) (k : Fin b)
    (hu : ∀ p ∈ E j, chartExpression u p = 0)
    (hw : ∀ p ∈ E j, chartExpression w p = 0) (hne : u k ≠ w k)
    (P : List (Formula K (Fin m)))
    [IsDomain (affineEquations (E j))]
    {A F : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Field F] [Algebra A F]
    [Algebra ℂ F] [IsScalarTower ℂ A F] [IsFractionRing A F]
    (r : Fin m → A) (full : Algebra.adjoin ℂ (Set.range r) = ⊤)
    (rel : relations r (baseEquations ℂ P))
    (σ : affineEquations (E j) →ₐ[ℂ] F)
    (inj : Function.Injective σ)
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : relations x P)
    (refs : SchemeCitations) (ref : SimmonsTowsner (AlgebraicClosure K))

    (complexRef : SimmonsTowsner ℂ)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (sectionData : ∀ (c : ℕ) (z : Fin c → ℂ)
      (T : Fin b → List (Formula K (Fin b ⊕ Fin c))),
      (∀ i, (T i).map (specializeGraphParameter z) = E i) →
      ∃ model : Query K (Fin c), Query.holds id model z ∧
      ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
        [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
        Query.holds id model (fun i => (y i : AlgebraicClosure K)) →
        let H := fun i => (T i).map (specializeGraphParameter y)
        ∀ dim : ℕ, 0 < dim → topologicalKrullDim (equationTarget H) = dim →
          ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
            [IsProper (equationBase H)], NegativeSectionProof (equationBase H) dim) :
    HitPowerData a := by
  classical
  obtain ⟨c,z,T,G,B,D,eq,sm,pr,l₀,l₁,points⟩ :=
    complexMarkedAtlas π g e E K complexRef patch j u w k hu hw hne
  obtain ⟨model,ok,sections⟩ := sectionData c z T eq
  refine presentedPositiveHit model z ok T j G B D sm pr l₀ l₁ k points P (E j)
    (eq j) r full rel σ inj C base x hx hp refs ref ?_
  intro L nf fin dec enc y check
  obtain ⟨α,gen⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨field,hf⟩ := Payload.fieldCode α gen _ rfl
  obtain ⟨_,t,pass⟩ := (certifiedProjective_check T G B D ref (fieldDecision decideAtlas α field hf)
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) j y check.2.1).mp check.2.2
  obtain ⟨_,smooth,proper,_,_⟩ := equation_atlas_checked _ ref
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) _ t pass
  refine ⟨empty _,?_⟩
  intro dim pos hdim integ
  exact @sections L nf fin dec enc y check.1 dim pos hdim integ smooth proper
#print axioms complexSourceHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
