import AtlasSection27Hit
import AtlasSeed22Actual
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 5200
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Infinite Ω]
    (root : Ranked K) (solvers : primeSolverReference)
    (ι : AlgebraicClosure K →ₐ[K] Ω)
    (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)

open CategoryTheory.Limits Atlas.Query
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
include root solvers ι ext large ref refs in
theorem q473StrataSectionStep [Algebra K ℂ] (a : Ranked K) (mem : generated root (rebuilt vojtaSeed) a)
    [GeometricallyIntegral a.family.t] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π]
    (seeds : ∀ j, ∃ C : SeedAtlas a j, C.chart ≫ (a.family.powers.q j ≫ a.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (absRef : SimmonsTowsner (AlgebraicClosure K))

    (complexRef : SimmonsTowsner ℂ)
    (emptyAll : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
 {n b : ℕ}
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [GeometricallyIrreducible π]
    (pos : 0 < topologicalKrullDim X)
    (domMap : (pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))).RationalMap X)
    [domMap.IsDominant] [domMap.IsOver (pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) π]
    (finiteCharts : ∀ (E : Fin b → List (Formula ℂ (Fin b))),
      allPatchRelations π g (Equiv.refl _) E → ∀ (c : ℕ) (z : Fin c → ℂ)
      (T : Fin b → List (Formula K (Fin b ⊕ Fin c))),
      (∀ i, (T i).map (specializeGraphParameter z) = E i) →
      ∃ (q : ℕ) (ι : Fin c → Fin q) (w : Fin q → ℂ) (r p m : ℕ)
        (test : SectionTest21 K r p m q) (code : CrossCode22 K r p q)
        (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin q)) (A : Fin r → Fin p → Formula K (Fin p ⊕ Fin q)) (B : Fin r → Formula K (Fin p ⊕ Fin q)) (U V : Fin r → Formula K (Fin p ⊕ Fin q)) (t : Transition27 K r p q) (extra : Query K (Fin q)),
        let ask := t.ask (test.E code.i) A B U V
        let pivot := pivotQuery25 (test.E code.i) code.H U V code.D
        let P := fun j => fractionQuery23 (test.E code.i) (A j) (B j) (test.P j) (code.P j) code.D
        let Q := fun j => fractionQuery23 (test.E code.i) (A j) (B j) (test.Q j) (code.Q j) code.D
        w ∘ ι = z ∧ Query.holds id extra w ∧ (∀ j, Query.holds id (ask j) w) ∧ Query.holds id pivot w ∧ (∀ j, Query.holds id (P j) w) ∧ (∀ j, Query.holds id (Q j) w) ∧
        Query.holds id (detQuery22 (test.E code.i) (test.V code.i) S N code.T code.D) w ∧
        Query.holds id (code.query test) w ∧ Query.holds id test.query w ∧
      ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
        [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin q → L),
        Query.holds id (.both (.both (.both (appendQueries25 (appendQueries25 (.both (appendQueries25 extra r ask) pivot) r P) r Q) (detQuery22 (test.E code.i) (test.V code.i) S N code.T code.D)) (code.query test)) test.query) (fun i => (y i : AlgebraicClosure K)) →
        let H := fun i => (T i).map (specializeGraphParameter (y ∘ ι))
        ∀ dim : ℕ, 0 < dim → topologicalKrullDim (equationTarget H) = dim →
          ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
            [IsProper (equationBase H)]
            [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
            allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
              code.GeoRaw27 test S N H y A B U V t)
    [GeometricallyIrreducible a.family.t] (ha : AtlasLocal a)
    [IsIntegral a.family.B] (hr : 0 < a.r) (hd : 0 < a.d)
    (dim : topologicalKrullDim a.family.B ≤ a.d.pred)
    (bd : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    (α : K) (field : Coeff) (rep : Payload.Represents field α) :
    ∃ j, CheckedGraphAt a j ∧
      ∃ Z : Set ↥(a.family.powers.W j), IsClosed Z ∧ Zᶜ.Nonempty ∧
        ∃ c, realizedStep ComplexPromised ⟨a,ha.good⟩ c ∧
          Candidate.decreases (measure ComplexPromised) ⟨a,ha.good⟩ c = true := by
  have data := dominantSectionGeo27 a seeds refs absRef complexRef emptyAll π g pos domMap finiteCharts
  obtain ⟨fields, _, steps⟩ := firstVojtaRunCut22 root solvers ι
    (fun _ ↦ by intros; apply emptyAll) ext large ref refs absRef
  obtain ⟨j, checked, rest⟩ := steps ⟨a,mem⟩ data ha hr hd dim bd α field rep
  refine ⟨j, checked, ?_⟩
  obtain ⟨r, dom, rest'⟩ := rest
  obtain ⟨C, present, table, v, req, out, q, k, hg, ho, hread, hk,
    cut, valid, avoid, Z, closed, live, chart, i, rebuilt, seed, tail⟩ := rest'
  obtain ⟨sub, good, step⟩ := tail
  exact ⟨Z, closed, live, _, step.1, step.2⟩
#print axioms q473StrataSectionStep
end Q473Plus.Effect.FiniteProof

