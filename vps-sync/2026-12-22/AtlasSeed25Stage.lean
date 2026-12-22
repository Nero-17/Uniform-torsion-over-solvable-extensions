import AtlasSeed25Power
import AtlasSeed25Geometric
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K Ω : Type} [Field K] [Encodable K] [DecidableEq K]
    [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K))
    (a : Ranked K)

theorem seed25StageComm (j : ℕ) :
    a.family.powers.p j ≫ (a.family.powers.q j ≫ a.family.t) =
      a.family.powers.q (j+1) ≫ a.family.t := by
  rw [← Category.assoc, a.family.powers.comp j]

abbrev seed25StagePoint (j : ℕ) :=
  seed25Point s (a.family.powers.q j ≫ a.family.t)

noncomputable def seed25StageForget (j : ℕ) :
    seed25StagePoint s a (j+1) → seed25StagePoint s a j :=
  seed25Forget s _ _ (a.family.powers.p j) (seed25StageComm a j)

noncomputable def seed25StageUnderlying (j : ℕ) :
    seed25StagePoint s a j → ↥(a.family.powers.W j) :=
  seed25Underlying s (a.family.powers.q j ≫ a.family.t)

theorem seed25StageExtend [IsAlgClosed Ω] [LocallyOfFiniteType a.family.π]
    {n : ℕ} (C : SeedAtlas a n) (k : ℕ)
    (valid : (seedStage a n C.D C.chart C.x k).Valid)
    (j : ℕ) (hj : j < n) (v : seed25StagePoint s a j)
    (h : ∃ u, u ∈ (seedStage a n C.D C.chart C.x k).V (j+1) ∧
      a.family.powers.p j u = seed25StageUnderlying s a j v) :
    ∃ r, seed25StageForget s a j r = v ∧
      seed25StageUnderlying s a (j+1) r ∈ (seedStage a n C.D C.chart C.x k).V (j+1) := by
  have := seed25PowerLft a j
  exact seed25Extend s _ _ (a.family.powers.p j) (seed25StageComm a j)
    _ (seed25PowerOpen C k valid j hj) v h

#print axioms seed25StageExtend
end Q473Plus.Effect.FiniteProof.Project19
