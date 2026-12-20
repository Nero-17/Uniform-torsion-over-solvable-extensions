import AtlasHitAffine
import AtlasDominantSpec
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

theorem hitDominantJoin [Algebra K ℂ] {a : Ranked K} {n : ℕ}
    {c b m : ℕ} (model : Query K (Fin c)) (z : Fin c → ℂ) (ok : Query.holds id model z)
    (E : List (Formula K (Fin b ⊕ Fin c)))
    (P : List (Formula K (Fin m))) (f : Formula K (Fin (m+c)))
    [IsDomain (affineEquations (E.map (specializeGraphParameter z)))]
    (φ : Spec (CommRingCat.of (affineEquations ((sourceParamTable P f).map (specializeGraphParameter z)))) ⟶
      Spec (CommRingCat.of (affineEquations (E.map (specializeGraphParameter z)))))
    [IsDominant φ]
    (sq : φ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineEquations (E.map (specializeGraphParameter z))))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineEquations ((sourceParamTable P f).map (specializeGraphParameter z))))))
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : relations x P)
    (realize : ∀ (d : ℕ) (i : Fin c → Fin d)
      (w : Formula K (Fin b ⊕ Fin d)) (g : Fin b → Formula K (Fin (m+1) ⊕ Fin d))
      (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin d → L),
      Algebra.adjoin K (Set.range y) = ⊤ →
      Query.holds id (regularGraph (model.rename i) (basicPatch (E.map (fun p => p.relabel (Sum.map id i))) w) (vanishes (E.map (fun p => p.relabel (Sum.map id i))))
        (vanishes (sourceParamTable P (sourceRelabel (m := m) i f))) (graphEqs g)) (fun i => (y i : AlgebraicClosure K)) →
      ∃ (H : Fin b → List (Formula L (Fin b))) (j : Fin b)
        (α : L) (field : Coeff) (rep : Payload.Represents field α) (ticket : ℕ),
        equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true ∧
        H j = E.map (specializeGraphParameter (y ∘ i)) ∧ j ∈ liveIndices H ∧
          emptyLogReference (equationBase H) ∧
          ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim ∧
            ∀ [inst : IsIntegral (equationTarget H)], ∃ D, fixedCanonical (equationBase H) D ∧
              ratioDimension (equationBase H) D = dim) :
    HitPowerData a := by
  obtain ⟨σ, inj, _⟩ := atlasDominantSpec φ sq
  exact hitAffineJoin model z ok E P f σ inj C base x hx hp realize

#print axioms hitDominantJoin
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
