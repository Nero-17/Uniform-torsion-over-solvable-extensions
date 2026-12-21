import PositiveSeed
import SamplesZeroPoints
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K}

set_option maxHeartbeats 1800000 in
theorem positive_seed_zero_bound (C : SeedAtlas a 0)
    {L I : Type} [Field L] [NumberField L] [DecidableEq L] [Fintype I]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback (a.family.powers.q 0 ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
    (ext : NormalizedExtension) :

    ExactAnswer t solvers (fun Z =>
      let U := pullback.fst (a.family.powers.q 0 ≫ a.family.t) f '' (j '' (p ⁻¹' Zᶜ))
      IsOpen U ∧ U.Nonempty ∧
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a 0 C.D C.chart C.x i

      ∃ h : s.Valid, s.V 0 ⊆ U ∧
        (∀ k, a.family.occurs k → (s.actualLabels h (some none)).family.occurs k) ∧
        (∀ B : ℕ, (∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ B) →
          ∀ k, a.family.occurs k → k ≤ B)) := by
  obtain ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid⟩ :=
    positive_seed C f j p t compat g empty solvers citations hd dimension general ext
  let s := seedStage a 0 C.D C.chart C.x i
  have transfer : ∀ k, a.family.occurs k →
      (s.actualLabels h (some none)).family.occurs k := by
    rintro k ⟨b,hb,⟨points⟩⟩
    exact (s.zero_points_base h avoid hb points).2.2
  exact ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,transfer,
    fun _ bound k hk => bound k (transfer k hk)⟩

#print axioms positive_seed_zero_bound
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
