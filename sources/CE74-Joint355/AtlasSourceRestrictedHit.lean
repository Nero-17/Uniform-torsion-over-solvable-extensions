import AtlasSourceRestriction
import AtlasSourceSmoothModelHit
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped TensorProduct
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem sourceRestrictedHit [Algebra K ℂ] {a : Ranked K} {n : ℕ}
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
    [GeometricallyIntegral a.family.t] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π]
    {Y : Scheme.{0}} [IsIntegral Y] (t : Y ⟶ Spec (CommRingCat.of ℂ))
    (k : Spec (CommRingCat.of (affineEquations ((T j).map (specializeGraphParameter z)))) ⟶ Y)
    [IsOpenImmersion k]
    (baseT : k ≫ t = Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (affineEquations ((T j).map (specializeGraphParameter z))))))
    {M V : Scheme.{0}} (q : M ⟶ a.family.B) (d : V ⟶ a.family.B)
    (i : V ⟶ a.family.X) (j' : V ⟶ M) [IsOpenImmersion i] [IsOpenImmersion j']
    (e : i ≫ a.family.π = d) (h : j' ≫ q = d) (U : a.family.B.Opens)
    [Nonempty U] [IsDominant d]
    [GeometricallyIntegral (pullback.snd q U.ι)] [Smooth (pullback.snd q U.ι)]
    (f : (pullback ((sourceRestriction q a.family.t U).powers.q n ≫ (sourceRestriction q a.family.t U).t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))).RationalMap Y)
    [f.IsDominant] [f.IsOver (pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) t]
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
  obtain ⟨ne,gi,l,r,ol,orr,el,er⟩ := sourceCommonRestriction a.family q d i j' e h U
  have lf : LocallyOfFiniteType (sourceRestriction q a.family.t U).t :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ a.family.t))
  have ov : IsOpenImmersion (show (sourceRestriction d a.family.t U).B ⟶ a.family.B from U.ι) :=
    inferInstanceAs (IsOpenImmersion U.ι)
  have oj : IsOpenImmersion (show (sourceRestriction d a.family.t U).B ⟶ (sourceRestriction q a.family.t U).B from 𝟙 U.toScheme) :=
    inferInstanceAs (IsOpenImmersion (𝟙 U.toScheme))
  have sm : Smooth (sourceRestriction q a.family.t U).π := ‹Smooth (pullback.snd q U.ι)›
  have gp : GeometricallyIntegral (sourceRestriction q a.family.t U).π := ‹GeometricallyIntegral (pullback.snd q U.ι)›
  exact sourceSmoothModelHit model z ok T j G B D smoothOK projectiveOK P C base x hx hp
    t k baseT (sourceRestriction d a.family.t U) (sourceRestriction q a.family.t U)
    l U.ι el rfl r (𝟙 U.toScheme) (by simpa [sourceRestriction] using er) (by simp [sourceRestriction]) f refs ref realize
#print axioms sourceRestrictedHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
