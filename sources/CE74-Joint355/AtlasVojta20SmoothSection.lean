import AtlasSourceSmoothModelHit
import AtlasSectionRealize19
import AtlasVojta20Seed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped TensorProduct
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem sourceSmoothSectionHit [Algebra K ℂ] {ranked : Ranked K} {power : ℕ}
    {c b : ℕ} (z : Fin c → ℂ)
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (smoothOK : Query.holds id (liveJacobianParam T G B D) z)
    (projectiveOK : Query.holds id (projectiveParam T j) z)
    [IsDomain (affineEquations ((T j).map (specializeGraphParameter z)))]
    (ha : AtlasLocal ranked) [IsIntegral ranked.family.B]
    (hr : 0 < ranked.r) (hd : 0 < ranked.d)
    (dim : topologicalKrullDim ranked.family.B ≤ ranked.d.pred)
    (bd : ∀ b, topologicalKrullDim ↥(ranked.family.π ⁻¹' {b}) < ranked.r)
    [GeometricallyIntegral ranked.family.t] [LocallyOfFiniteType ranked.family.t]
    [GeometricallyIntegral ranked.family.π] [Smooth ranked.family.π]
    {Y : Scheme.{0}} [IsIntegral Y] (t : Y ⟶ Spec (CommRingCat.of ℂ))
    (patch : Spec (CommRingCat.of (affineEquations ((T j).map (specializeGraphParameter z)))) ⟶ Y)
    [IsOpenImmersion patch]
    (baseT : patch ≫ t = Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (affineEquations ((T j).map (specializeGraphParameter z))))))
    (F₀ H : GeometricFamily K)
    (u : F₀.X ⟶ ranked.family.X) (v : F₀.B ⟶ ranked.family.B)
    [IsOpenImmersion u] [IsOpenImmersion v]
    (eq : u ≫ ranked.family.π = F₀.π ≫ v) (ev : v ≫ ranked.family.t = F₀.t)
    (ι : F₀.X ⟶ H.X) (j' : F₀.B ⟶ H.B)
    [IsOpenImmersion ι] [IsOpenImmersion j']
    (ei : ι ≫ H.π = F₀.π ≫ j') (ej : j' ≫ H.t = F₀.t)
    [Nonempty F₀.X] [GeometricallyIntegral H.t] [LocallyOfFiniteType H.t]
    [GeometricallyIntegral H.π] [Smooth H.π]
    (f : (pullback (H.powers.q power ≫ H.t) (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))).RationalMap Y)
    [f.IsDominant] [f.IsOver (pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) t]
    (refs : SchemeCitations) (ref : SimmonsTowsner (AlgebraicClosure K))
    {n r : ℕ}
    (l₀ l₁ : Fin b → Fin c) (k a : Fin b) (extra : Query K (Fin c))
    (N : Formula K (Fin b ⊕ Fin c)) (F : Fin r → List (Formula K (Fin n ⊕ Fin c)))
    (l s i o : Fin r → Fin n)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (charts : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      let H := fun k => (T k).map (specializeGraphParameter y)
      Query.holds id extra (fun u => (y u : AlgebraicClosure K)) →
      ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
        [IsProper (equationBase H)]
        [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
        allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
        Nonempty (SectionChartData H y a N F l s i o))
    (ok : Query.holds id (.both (markedPair (T j) l₀ l₁ k) (.both extra
        (.both (sectionPointQuery (T a) N) (overlapConj 1
        (fun u => sectionGlueParam (F u) (l u) (s u) (i u) (o u)))))) z) :
    HitPowerData ranked := by
  have ready := vojtaSeed_active ranked ha hr hd dim bd power
  obtain ⟨C,eqC⟩ := Option.isSome_iff_exists.mp ready
  have base := (vojtaSeed_compatible ranked power C eqC).2
  exact sourceSmoothModelHit (a := ranked) (n := power) _ z ok T j G B D smoothOK projectiveOK C.E
    C base C.x C.full C.rel t patch baseT F₀ H u v eq ev ι j' ei ej f refs ref
    (sectionRealize19 T j G B D l₀ l₁ k a extra N F l s i o ref empty charts)
#print axioms sourceSmoothSectionHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
