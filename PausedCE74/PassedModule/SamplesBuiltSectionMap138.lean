import AtlasSectionRealize19
import AtlasSourceBuiltHit
import Q473Plus.Effect.BuildSeed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped TensorProduct
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem samplesBuiltSectionMap138 [Algebra K ℂ] {a : Ranked K} {n : ℕ}
    {c b : ℕ} (z : Fin c → ℂ)
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (smoothOK : Query.holds id (liveJacobianParam T G B D) z)
    (projectiveOK : Query.holds id (projectiveParam T j) z)

    [IsDomain (affineEquations ((T j).map (specializeGraphParameter z)))]
    [IsIntegral (a.family.powers.W n)]
    [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    [IrreducibleSpace a.family.B]
    (hr : 0 < a.r) (hd : 0 < a.d)
    (dim : topologicalKrullDim a.family.B ≤ a.d.pred)
    (Dbound : ℕ → ℕ)
    (bound : ∀ i < n, topologicalKrullDim (a.family.powers.W i) < Dbound i)
    (irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(a.family.powers.p i ⁻¹' {b}))
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.family.powers.p i ⁻¹' {b}) ≤ a.r.pred)
    [GeometricallyIntegral a.family.t] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π]
    {Y : Scheme.{0}} [IsIntegral Y] (t : Y ⟶ Spec (CommRingCat.of ℂ))
    (patch : Spec (CommRingCat.of (affineEquations ((T j).map (specializeGraphParameter z)))) ⟶ Y)
    [IsOpenImmersion patch]
    (baseT : patch ≫ t = Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (affineEquations ((T j).map (specializeGraphParameter z))))))
    {M V : Scheme.{0}} (q : M ⟶ a.family.B) (d : V ⟶ a.family.B)
    (inc : V ⟶ a.family.X) (j' : V ⟶ M) [IsOpenImmersion inc] [IsOpenImmersion j']
    (e : inc ≫ a.family.π = d) (h : j' ≫ q = d) (U : a.family.B.Opens)
    [Nonempty U] [IsDominant d]
    [GeometricallyIntegral (pullback.snd q U.ι)] [Smooth (pullback.snd q U.ι)]
    (f : (pullback ((sourceRestriction q a.family.t U).powers.q n ≫ (sourceRestriction q a.family.t U).t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))).RationalMap Y)
    [f.IsDominant] [f.IsOver (pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) t]
    (refs : SchemeCitations) (ref : SimmonsTowsner (AlgebraicClosure K))
    {n₀ r : ℕ}
    (l₀ l₁ : Fin b → Fin c) (k idx : Fin b) (extra : Query K (Fin c))
    (N : Formula K (Fin b ⊕ Fin c)) (F : Fin r → List (Formula K (Fin n₀ ⊕ Fin c)))
    (l s i o : Fin r → Fin n₀)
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
        Nonempty (SectionChartData H y idx N F l s i o))
    (ok : Query.holds id (.both (markedPair (T j) l₀ l₁ k) (.both extra
        (.both (sectionPointQuery (T idx) N) (overlapConj 1
        (fun u => sectionGlueParam (F u) (l u) (s u) (i u) (o u)))))) z) :
    AtlasPowerMap a := by
  exact (sourceBuiltHit (a := a) (n := n) _ z ok T j G B D smoothOK projectiveOK
    hr hd dim Dbound bound irr fib t patch baseT q d inc j' e h U f refs ref
    (sectionRealize19 T j G B D l₀ l₁ k idx extra N F l s i o ref empty charts)).descend ref
#print axioms samplesBuiltSectionMap138
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
