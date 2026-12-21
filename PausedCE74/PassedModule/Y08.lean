import W08
import W09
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
theorem positive_seed_actual_samples_Y08 (C : SeedAtlas a n)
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
        ∀ (pool : Finset (Fin m)) (l : ℕ),
          ∃ e : Option (Fin n),
            let child := (s.actualLabels h (some e)).family
            ∃ base, child.valid base ∧
            ∃ emb : Fin m ↪ child.points base,
            ∃ samples : (Fin l → ↥pool) ↪ (Fin l → child.points base),
              (∀ x k, samples x k = emb (x k).val) ∧
              Fintype.card (Fin l → ↥pool) ≤ cost e ^ l ∧
              cost e ^ l ≤ (max (Finset.univ.sup fun k : Fin n => cost (some k)) (cost none)) ^ l) := by
  obtain ⟨R,ring,dom,alg,k,imm,r,base,op,ne,avoidU,i,test,seen,h,sub,_⟩ :=
    positive_seed_actual_child_W08 C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R,ring,dom,alg,k,imm,r,base,op,ne,avoidU,i,test,seen,h,sub,?_⟩
  intro cost checked m hm pool l
  obtain ⟨b,hb,⟨points⟩⟩ := hm
  exact Stage.w09_actual_child_samples (seedStage a n C.D C.chart C.x i)
    h points hb sub avoidU cost checked pool l

#print axioms positive_seed_actual_samples_Y08
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
