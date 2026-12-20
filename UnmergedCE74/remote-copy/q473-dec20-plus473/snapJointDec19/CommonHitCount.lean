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
inductive HitPowerData [Algebra K ℂ] (a : Ranked K) : Prop where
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
        (α : L) (field : Coeff) (rep : Payload.Represents field α) (ticket : ℕ),
        equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true ∧
        H i = E.map (specializeGraphParameter y) ∧ i ∈ liveIndices H ∧
          emptyLogReference (equationBase H) ∧
          ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim ∧
            ∀ [inst : IsIntegral (equationTarget H)], ∃ D, fixedCanonical (equationBase H) D ∧
              ratioDimension (equationBase H) D = dim) :
    HitPowerData a

theorem HitPowerData.descend {a : Ranked K} [Algebra K ℂ]
    (h : HitPowerData a) (ref : SimmonsTowsner (AlgebraicClosure K)) :
    AtlasPowerMap a := by
  cases h with
  | chart n c b m model z E w C base x hx P hp f G cov total realize =>
    exact powerMap_hit (a := a) (n := n) model z E w C base x hx P hp f G cov total ref realize
#print axioms HitPowerData.descend
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Ranked
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof Atlas Atlas.Query
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
theorem atlasHitCount {R I : Type} [Field R] [NumberField R] [Algebra R ℂ] [Encodable R] [DecidableEq R]
    [Fintype I] {J : I → Type} [∀ i, Finite (J i)]
    (A : ∀ i, Set (MvPolynomial (J i) R)) (D : ℕ)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (geometry : ∀ {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of ℂ))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t)
    (gt : ∀ i, ∀ {K : Type} [Field K] [Algebra ℂ K]
      (ι : R →+* ℂ) (y : algebraPoints (MvPolynomial.map ι '' A i) K),
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range y.val)))
    (ref : SimmonsTowsner (AlgebraicClosure R))
    (charts : ∀ (d : Ranked R) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → Ranked.ChildTags.HitPowerData d) :
    ∃ b : I → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ D → Tree (cutRanked (A i) e) (b i e)) ∧
      ∀ (L : Type) [Field L] [Algebra R L] [FiniteDimensional R L],
        Module.finrank R L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (A i) L) → Y),
        Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) := by
  apply atlasComplexCharts A D solvers citations ext geometry gt
  intro d m gi sm good ib ft hm
  exact (charts d m gi sm good ib ft hm).descend ref
#print axioms atlasHitCount
end Q473Plus.Effect.Degree
