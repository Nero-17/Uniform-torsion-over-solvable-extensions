import Q473SamplesAvoidLift
import Positive
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_seed_normalized (C : SeedAtlas a n)
    {L I : Type} [Field L] [NumberField L] [DecidableEq L] [Fintype I]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
    (ext : NormalizedExtension) :

    ExactAnswer t solvers (fun Z =>
      let U := pullback.fst (a.family.powers.q n ≫ a.family.t) f '' (j '' (p ⁻¹' Zᶜ))
      IsOpen U ∧ U.Nonempty ∧
    (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U) ∧
    (∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a n C.D C.chart C.x i
      s.Valid ∧ s.V n ⊆ U ∧
      ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ s.V n) ∧
    ∀ (A : GeometricFamily L) (m : ℕ) (V : Set ↥(A.powers.W m))
      (r₀ p₀ : ℕ) (graph : Query L (Fin r₀ ⊕ Fin p₀))
      (target : Set (Fin r₀ → AlgebraicClosure L))
      (eval : (Fin r₀ → AlgebraicClosure L) → ↥T),
      (∀ w : Fin r₀ → L, (algebraMap L (AlgebraicClosure L) ∘ w) ∈ target →
        ∃ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ ∧
          y (IsLocalRing.closedPoint L) = eval (algebraMap L (AlgebraicClosure L) ∘ w)) →
      (∀ z : Spec (CommRingCat.of L) ⟶ A.powers.W m,
        z ≫ A.powers.q m ≫ A.t = 𝟙 _ → z (IsLocalRing.closedPoint L) ∈ V →
        ∃ x : Fin p₀ → L, ∃! y : Fin r₀ → AlgebraicClosure L,
          Atlas.Query.holds id graph (Sum.elim y (algebraMap L (AlgebraicClosure L) ∘ x))) →
      (∀ (x : Fin p₀ → L) (y : Fin r₀ → AlgebraicClosure L),
        Atlas.Query.holds id graph (Sum.elim y (algebraMap L (AlgebraicClosure L) ∘ x)) →
        y ∈ target ∧ eval y ∉ Z) →
      ∀ z : Spec (CommRingCat.of L) ⟶ A.powers.W m,
        z ≫ A.powers.q m ≫ A.t = 𝟙 _ → z (IsLocalRing.closedPoint L) ∉ V) := by
  obtain ⟨R,ring,dom,alg,k,imm,r,base,cl,miss,cover⟩ :=
    validatedPositive t g empty solvers citations hd dimension general ext
  have op := fixed_power_open _ f j p t compat _ cl ⟨genericPoint T,miss⟩ cover
  refine ⟨R,ring,dom,alg,k,imm,r,base,op.1,op.2.1,op.2.2,seed_avoid C _ op.1 op.2.1 op.2.2,?_⟩
  intro A m V r₀ p₀ graph target eval realize encode off
  refine FiniteProof.sample_avoid_normalized A m V graph target
    (eval ⁻¹' (exactCurveCut k (evaluateRing r.α (List.ofFn r.x) r.out.2) r.sectionValue))
    ?_ encode off
  intro w hw
  obtain ⟨y,hy,eq⟩ := realize w hw
  have h := cover y hy
  rw [eq] at h
  exact h
#print axioms positive_seed_normalized
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags




