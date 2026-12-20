import AtlasSectionRealize19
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

theorem sourceSectionRationalHit [Algebra K ℂ] {ranked : Ranked K} {power : ℕ}
    {c b m : ℕ} (z : Fin c → ℂ)
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (smoothOK : Query.holds id (liveJacobianParam T G B D) z)
    (projectiveOK : Query.holds id (projectiveParam T j) z)
    (P : List (Formula K (Fin m)))
    [IsDomain (affineEquations ((T j).map (specializeGraphParameter z)))]
    (C : SeedAtlas ranked power)
    (base : C.chart ≫ (ranked.family.powers.q power ≫ ranked.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : relations x P)
    [IsDomain (C.R ⊗[K] ℂ)]
    [IrreducibleSpace ↥(pullback (ranked.family.powers.q power ≫ ranked.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ))))]
    {Y : Scheme.{0}} [IsIntegral Y] (t : Y ⟶ Spec (CommRingCat.of ℂ))
    (patch : Spec (CommRingCat.of (affineEquations ((T j).map (specializeGraphParameter z)))) ⟶ Y)
    [IsOpenImmersion patch]
    (baseT : patch ≫ t = Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (affineEquations ((T j).map (specializeGraphParameter z))))))
    {W V : Scheme.{0}} [IsIntegral W]
    (common : V ⟶ pullback (ranked.family.powers.q power ≫ ranked.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) [IsOpenImmersion common]
    (rMap : V ⟶ W) [IsOpenImmersion rMap] [IsDominant rMap]

    (w : W ⟶ Spec (CommRingCat.of ℂ))
    (left : rMap ≫ w = common ≫ pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ))))
    (f : W.RationalMap Y) [f.IsDominant] [f.IsOver w t]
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
  exact sourceCommonRationalHit (K := K) (a := ranked) (n := power) _ z ok T j G B D smoothOK projectiveOK P C base x hx hp
    t patch baseT common rMap w left f refs ref
    (sectionRealize19 T j G B D l₀ l₁ k a extra N F l s i o ref empty charts)
#print axioms sourceSectionRationalHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
