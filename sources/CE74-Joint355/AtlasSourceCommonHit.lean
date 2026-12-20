import AtlasSourceCommonDominance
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

theorem sourceCommonHit [Algebra K ℂ] {a : Ranked K} {n : ℕ}
    {c b m : ℕ} (model : Query K (Fin c)) (z : Fin c → ℂ) (ok : Query.holds id model z)
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (smoothOK : Query.holds id (liveJacobianParam T G B D) z)
    (projectiveOK : Query.holds id (projectiveParam T j) z)
    (P : List (Formula K (Fin m)))
    [IsDomain (affineEquations ((T j).map (specializeGraphParameter z)))]
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : relations x P)
    [IsDomain (C.R ⊗[K] ℂ)]
    [IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ))))]
    {Y : Scheme.{0}} [IsIntegral Y] (t : Y ⟶ Spec (CommRingCat.of ℂ))
    (k : Spec (CommRingCat.of (affineEquations ((T j).map (specializeGraphParameter z)))) ⟶ Y)
    [IsOpenImmersion k]
    (baseT : k ≫ t = Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (affineEquations ((T j).map (specializeGraphParameter z))))))
    {W V U : Scheme.{0}} [IrreducibleSpace U] [Nonempty U]
    (l : V ⟶ pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) [IsOpenImmersion l]
    (r : V ⟶ W) [IsOpenImmersion r] [IsDominant r]
    (u : U ⟶ W) [IsOpenImmersion u] (p : U ⟶ Y) [IsDominant p]
    (w : W ⟶ Spec (CommRingCat.of ℂ))
    (left : r ≫ w = l ≫ pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ))))
    (right : p ≫ t = u ≫ w)
    (refs : SchemeCitations) (ref : SimmonsTowsner (AlgebraicClosure K))
    (realize : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      Query.holds id (.both model (.both (liveJacobianParam T G B D) (projectiveParam T j)))
        (fun i => (y i : AlgebraicClosure K)) →
      let H := fun k => (T k).map (specializeGraphParameter y)
      emptyLogReference (equationBase H) ∧
          ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim ∧
            ∀ [inst : IsIntegral (equationTarget H)], NegativeSectionProof (equationBase H) dim) :
    HitPowerData a := by
  let A := C.R ⊗[K] ℂ
  letI alg : Algebra ℂ (FractionRing A) :=
    ((algebraMap A (FractionRing A)).comp (algebraMap ℂ A)).toAlgebra
  letI : SMul ℂ (FractionRing A) := alg.toSMul
  letI : IsScalarTower ℂ A (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := A) (A := FractionRing A) fun _ => rfl
  obtain ⟨σ,inj⟩ := sourceCommonDominance (F := FractionRing A) C base t k baseT l r u p w left right
  exact sourceKernelHit model z ok T j G B D smoothOK projectiveOK P C base x hx hp σ inj refs ref realize
#print axioms sourceCommonHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


