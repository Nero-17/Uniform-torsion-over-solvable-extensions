import MainVojtaRegular934
import MainChosenFrames934
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped TensorProduct
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem mainVojtaChosen934 [Algebra K ℂ] {a : Ranked K} {n b : ℕ}
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [GeometricallyIrreducible π]
    (pos : 0 < topologicalKrullDim X)
    (ha : AtlasLocal a) [IsIntegral a.family.B]
    (hr : 0 < a.r) (hd : 0 < a.d)
    (dim : topologicalKrullDim a.family.B ≤ a.d.pred)
    (bd : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    [GeometricallyIntegral a.family.t] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π]
    (F₀ H : GeometricFamily K)
    (u : F₀.X ⟶ a.family.X) (v : F₀.B ⟶ a.family.B)
    [IsOpenImmersion u] [IsOpenImmersion v]
    (eq : u ≫ a.family.π = F₀.π ≫ v) (ev : v ≫ a.family.t = F₀.t)
    (ι : F₀.X ⟶ H.X) (j' : F₀.B ⟶ H.B)
    [IsOpenImmersion ι] [IsOpenImmersion j']
    (ei : ι ≫ H.π = F₀.π ≫ j') (ej : j' ≫ H.t = F₀.t)
    [Nonempty F₀.X] [GeometricallyIntegral H.t] [LocallyOfFiniteType H.t]
    [GeometricallyIntegral H.π] [Smooth H.π]
    (f : (pullback (H.powers.q n ≫ H.t) (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))).RationalMap X)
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
              ∃ e : ℕ, 0 < e ∧ frameRegular934 (equationBase H) (equationCoordinates H)
                (chosenFrames934 (equationBase H) (equationCoordinates H)) e)
    (refs : SchemeCitations) : CertifiedPowerInput a ∧ HitPowerData a := by
  refine mainVojtaRegular934 π g pos ha hr hd dim bd F₀ H u v eq ev ι j' ei ej f ref complexRef empty ?_ refs
  intro E patch c z T same
  obtain ⟨d,inc,v,model,hv,ok,sections⟩ := sectionData E patch c z T same
  refine ⟨d,inc,v,model,hv,ok,?_⟩
  intro L nf fin dec enc y test H₁ m posm hm integ smooth proper closed patches
  obtain ⟨e,he,reg⟩ := sections L y test m posm hm patches
  exact chosenCover934 (equationBase H₁) (equationCoordinates H₁) e he reg

#print axioms mainVojtaChosen934
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
