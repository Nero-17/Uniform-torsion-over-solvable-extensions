import Q473SamplesFamilyTerminal
import PositiveSeed
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_seed_identity_reader (C : SeedAtlas a n)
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
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a n C.D C.chart C.x i
      ∃ h : s.Valid, s.V n ⊆ U ∧
        ∀ (verify : Option (Option (Fin n)) → Instruction (Option (Option (Fin n))) → ℕ → Bool),
        (∀ x u t, verify x u t = true → ∀ k, (s.actualLabels h x).family.occurs k →
          sampleCheck (fun j => (s.actualLabels h j).family.occurs) k u) →
        ∀ (trees : ∀ j, ∃ d, Derives (readPlans (parseCode verify)) (some j, d))
          {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
          (points : Fin k ↪ a.family.points b), a.family.valid b →
        (s.actualLabels h none).family.occurs k ∧
        k ≤ Finset.univ.sup (fun j =>
          (FiniteProof.bound (readPlans (parseCode verify)) (some j) (trees j)).val) ∧
        ∀ xs : List ℕ, xs.length = n → ¬ a.family.powers.good s.V points xs) := by
  obtain ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid⟩ :=
    positive_seed C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,?_⟩
  intro verify safe trees b k points hb
  exact Stage.family_terminal_reader (seedStage a n C.D C.chart C.x i)
    h avoid verify safe trees points hb

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
