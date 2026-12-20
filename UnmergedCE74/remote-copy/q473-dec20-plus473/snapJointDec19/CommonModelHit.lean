import CommonHitCount
import CommonModelTicket
import CommonHitData
import CommonGenerated
import CommonPowerDescent
import AtlasComplexCharts
import CommonCheckedDescent
import CommonDecided
import AtlasRecursiveGeometry
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
inductive ModelPowerData [Algebra K ℂ] (a : Ranked K) : Prop where
  | chart (n c b m : ℕ)
    (model : Query K (Fin c)) (z : Fin c → ℂ)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (P : List (Formula K (Fin m))) (hp : relations x P) (f : Formula K (Fin (m+c)))
    (G : Fin b → Formula K (Fin (m+1) ⊕ Fin c))
    (cov : coversPatch model (basicPatch E w) (vanishes (sourceParamTable P f)) (graphEqs G) z)
    (total : mapsToTarget (vanishes E) (vanishes (sourceParamTable P f)) (graphEqs G) z)
    (realize : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      Algebra.adjoin K (Set.range y) = ⊤ →
      Query.holds id (regularGraph model (basicPatch E w) (vanishes E)
        (vanishes (sourceParamTable P f)) (graphEqs G)) (fun i => (y i : AlgebraicClosure K)) →
      ∃ (H : Fin b → List (Formula L (Fin b))) (i : Fin b)
        (X : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective (Fin b)),
        IsIntegral X ∧ IsClosedImmersion (prod.lift π g) ∧ Smooth π ∧ GeometricallyIrreducible π ∧
        allPatchRelations π g (Equiv.refl _) H ∧ Nonempty (g ⁻¹ᵁ coordOpen i) ∧
        H i = E.map (specializeGraphParameter y) ∧
          emptyLogReference (equationBase H) ∧
          ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim ∧
            ∀ [inst : IsIntegral (equationTarget H)], ∃ D, fixedCanonical (equationBase H) D ∧
              ratioDimension (equationBase H) D = dim) :
    ModelPowerData a

theorem ModelPowerData.hit {a : Ranked K} [Algebra K ℂ]
    (h : ModelPowerData a) (ref : SimmonsTowsner (AlgebraicClosure K)) :
    HitPowerData a := by
  cases h with
  | chart n c b m model z E w C base x hx P hp f G cov total realize =>
    refine .chart n c b m model z E w C base x hx P hp f G cov total ?_
    intro L nf fin dec enc y gen check
    obtain ⟨H,i,X,π,g,ix,closed,sm,gi,r,ne,same,rest⟩ := realize L y gen check
    obtain ⟨α,field,rep,t,pass,live⟩ := model_ticket ref H π g r i ne
    exact ⟨H,i,α,field,rep,t,pass,same,live,rest⟩
#print axioms ModelPowerData.hit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
