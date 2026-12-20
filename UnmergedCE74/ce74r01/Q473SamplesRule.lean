import PositiveSeed
import A1010
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_seed_exceptional_rule (C : SeedAtlas a n)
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
      s.Valid ∧ s.V n ⊆ U ∧
      ∀ {α : Type} (family : α → GeometricFamily K) (x b : α) (fs : List α),
      family x = a.family → fs.length = n →
      family b = a.family.powers.basePart s.V →
      (∀ i < fs.length, family (fs[i]?.getD b) = a.family.powers.fibrePart s.V i) →
      ∀ M m : ℕ, (∀ j < fs.length, ∀ k, (family (fs[j]?.getD b)).occurs k → k ≤ M) → M < m → (family x).occurs m → (family b).occurs m) := by
  obtain ⟨R,ring,dom,alg,k,imm,r,base,op,ne,i,test,valid,sub,avoid⟩ :=
    positive_seed C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R,ring,dom,alg,k,imm,r,base,op,ne,i,test,valid,sub,?_⟩
  intro α family x b fs hx hn hb hf M m bounds large hm
  have transport (F : GeometricFamily K) (e : F = family x)
      (V : ∀ i, Set ↥(F.powers.W i))
      (baseEq : family b = F.powers.basePart V)
      (fibreEq : ∀ i < fs.length, family (fs[i]?.getD b) = F.powers.fibrePart V i)
      (avoids : ∀ z : Spec (CommRingCat.of K) ⟶ F.powers.W fs.length,
        z ≫ F.powers.q fs.length ≫ F.t = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ V fs.length) :
      (family b).occurs m := by
    subst F
    exact FiniteProof.projection_exceptional_sample family x b fs V baseEq fibreEq avoids M m bounds large hm
  apply transport a.family hx.symm (seedStage a n C.D C.chart C.x i).V hb hf
  rw [hn]
  exact avoid
#print axioms positive_seed_exceptional_rule
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

