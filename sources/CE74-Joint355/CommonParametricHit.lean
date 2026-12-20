import CommonAffineChecked
import AtlasProjectiveParam
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

theorem parametricCheckedHit [Algebra K ℂ] {a : Ranked K} {n : ℕ}
    {c b m : ℕ} (model : Query K (Fin c)) (z : Fin c → ℂ) (ok : Query.holds id model z)
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (projectiveOK : Query.holds id (projectiveParam T j) z)
    (P : List (Formula K (Fin m))) (f : Formula K (Fin (m+c)))
    [IsDomain (affineEquations ((T j).map (specializeGraphParameter z)))]
    (σ : affineEquations ((T j).map (specializeGraphParameter z)) →ₐ[ℂ]
      affineEquations ((sourceParamTable P f).map (specializeGraphParameter z)))
    (inj : Function.Injective σ)
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : relations x P)
    (refs : SchemeCitations) (ref : SimmonsTowsner (AlgebraicClosure K))
    (realize : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      Query.holds id model (fun i => (y i : AlgebraicClosure K)) →
      let H := fun k => (T k).map (specializeGraphParameter y)
      (∀ i ∈ liveIndices H, Algebra.Smooth L (MvPolynomial (Fin b) L ⧸ equationIdeal (H i))) ∧
          emptyLogReference (equationBase H) ∧
          ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim ∧
            ∀ [inst : IsIntegral (equationTarget H)], NegativeSectionProof (equationBase H) dim) :
    HitPowerData a := by
  refine affineCheckedHit (.both model (projectiveParam T j)) z ⟨ok,projectiveOK⟩
    (T j) P f σ inj C base x hx hp refs ?_
  intro L nf fin dec enc y check
  obtain ⟨sm,rest⟩ := realize L y check.1
  obtain ⟨α,gen⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨field,hf⟩ := Payload.fieldCode α gen _ rfl
  obtain ⟨_,t,pass⟩ := (projectiveParam_check ref (fieldDecision decideAtlas α field hf)
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) T j y sm).mp check.2
  exact ⟨_,j,α,field,hf,t,pass,rfl,rest⟩
#print axioms parametricCheckedHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
