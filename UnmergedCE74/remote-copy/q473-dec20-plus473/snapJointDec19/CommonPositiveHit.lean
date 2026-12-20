import AtlasSourceCertified
import CommonMarkedPair
import AtlasDimensionChecked
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

theorem positiveSourceHit [Algebra K ℂ] {a : Ranked K} {n : ℕ}
    {c b m : ℕ} (model : Query K (Fin c)) (z : Fin c → ℂ) (ok : Query.holds id model z)
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (smoothOK : Query.holds id (liveJacobianParam T G B D) z)
    (projectiveOK : Query.holds id (projectiveParam T j) z)
    (l₀ l₁ : Fin b → Fin c) (k : Fin b)
    (points : Query.holds id (markedPair (T j) l₀ l₁ k) z)
    (P : List (Formula K (Fin m)))
    [IsDomain (affineEquations ((T j).map (specializeGraphParameter z)))]
    {A F : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Field F] [Algebra A F]
    [Algebra ℂ F] [IsScalarTower ℂ A F] [IsFractionRing A F]
    (r : Fin m → A) (full : Algebra.adjoin ℂ (Set.range r) = ⊤)
    (rel : relations r (baseEquations ℂ P))
    (σ : affineEquations ((T j).map (specializeGraphParameter z)) →ₐ[ℂ] F)
    (inj : Function.Injective σ)
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : relations x P)
    (refs : SchemeCitations) (ref : SimmonsTowsner (AlgebraicClosure K))
    (realize : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      Query.holds id (.both model (.both (liveJacobianParam T G B D) (projectiveParam T j)))
        (fun i => (y i : AlgebraicClosure K)) →
      let H := fun k => (T k).map (specializeGraphParameter y)
      emptyLogReference (equationBase H) ∧
          ∀ dim : ℕ, 0 < dim → topologicalKrullDim (equationTarget H) = dim →
            ∀ [inst : IsIntegral (equationTarget H)], NegativeSectionProof (equationBase H) dim) :
    HitPowerData a := by

  classical
  refine sourceCertifiedHit (.both model (markedPair (T j) l₀ l₁ k)) z ⟨ok,points⟩
    T j G B D smoothOK projectiveOK P r full rel σ inj C base x hx hp refs ref ?_
  intro L nf fin dec enc y check
  have rest := realize L y ⟨check.1.1,check.2⟩
  obtain ⟨p,q,ne⟩ := (markedPair_spec (Ω := AlgebraicClosure K) (T j) l₀ l₁ k y).mp check.1.2
  obtain ⟨α,gen⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨field,hf⟩ := Payload.fieldCode α gen _ rfl

  obtain ⟨hj,t,pass⟩ := (certifiedProjective_check T G B D ref (fieldDecision decideAtlas α field hf)
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) j y check.2.1).mp check.2.2
  obtain ⟨dim,pos,eq⟩ := markedPair_dimension (fieldDecision decideAtlas α field hf) ref (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) _ t pass j hj (y ∘ l₀) (y ∘ l₁) p q k ne
  exact ⟨rest.1,dim,pos,eq,rest.2 dim pos eq⟩
#print axioms positiveSourceHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

