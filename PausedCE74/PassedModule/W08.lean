import P08
import U04ActualChild
import G64Avoid
import Q473SamplesAvoidSeed
import Q473SamplesStageOrdered
import Positive
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

open scoped Classical
set_option maxHeartbeats 1800000 in
theorem positive_seed_actual_child_W08 (C : SeedAtlas a n)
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
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      (∀ N : ℕ, i < N → i ∈ (Finset.range N).filter
        (fun k => seedValid C.x C.E C.rel k = true)) ∧
      let s := seedStage a n C.D C.chart C.x i
      ∃ h : s.Valid, s.V n ⊆ U ∧
      ∀ cost : Option (Fin n) → ℕ,
        (∀ e d, (s.actualLabels h (some e)).family.occurs d → d ≤ cost e) →
        ∀ m, a.family.occurs m →
        ∃ e : Option (Fin n), (s.actualLabels h (some e)).family.occurs m ∧
          (∃ base, (s.actualLabels h (some e)).family.valid base ∧
            Nonempty (Fin m ↪ (s.actualLabels h (some e)).family.points base)) ∧
          m ≤ cost e ∧ cost e ≤ max (Finset.univ.sup fun l : Fin n => cost (some l)) (cost none)) := by
  obtain ⟨R,ring,dom,alg,k,imm,r,base,op,ne,avoidU,i,test,pool,h,sub,_⟩ :=
    positive_seed_ordered_eventual_pool C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R,ring,dom,alg,k,imm,r,base,op,ne,avoidU,i,test,pool,h,sub,?_⟩
  intro cost checked m hm
  obtain ⟨b,hb,⟨points⟩⟩ := hm
  exact Stage.u04_actual_child_max (seedStage a n C.D C.chart C.x i)
    h points hb sub avoidU cost checked

#print axioms positive_seed_actual_child_W08
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
