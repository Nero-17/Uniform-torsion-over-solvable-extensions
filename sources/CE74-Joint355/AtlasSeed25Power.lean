import AtlasSeed23Prefix
import AtlasSeed24Extension

namespace Q473Plus.Effect.FiniteProof.Project19
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K Ω : Type} [Field K] [Encodable K] [DecidableEq K]
    [Field Ω] [IsAlgClosed Ω] {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
    (k : ℕ) (valid : (seedStage a n C.D C.chart C.x k).Valid)

omit [Encodable K] [DecidableEq K] in
theorem seed25PowerLft (b : Ranked K) [LocallyOfFiniteType b.family.π] (j : ℕ) :
    LocallyOfFiniteType (b.family.powers.p j) := by
  change LocallyOfFiniteType (Limits.pullback.fst (b.family.powers.q j) b.family.π)
  infer_instance

omit [DecidableEq K] in
include valid in
theorem seed25PowerOpen (j : ℕ) (hj : j < n) :
    IsOpen ((seedStage a n C.D C.chart C.x k).V (j+1)) :=
  (valid.op (j+1) hj).1

omit [DecidableEq K] in
include valid in
theorem seed25PowerLift [LocallyOfFiniteType a.family.π] (j : ℕ) (hj : j < n)
    (v : Spec (CommRingCat.of Ω) ⟶ a.family.powers.W j)
    (h : v (IsLocalRing.closedPoint Ω) ∈ (seedStage a n C.D C.chart C.x k).V j) :
    ∃ r : Spec (CommRingCat.of Ω) ⟶ a.family.powers.W (j+1),
      r ≫ a.family.powers.p j = v ∧
      r (IsLocalRing.closedPoint Ω) ∈ (seedStage a n C.D C.chart C.x k).V (j+1) := by
  have := seed25PowerLft a j
  rw [valid.proj j hj] at h
  exact seed24Extension (a.family.powers.p j)
    ⟨_,seed25PowerOpen C k valid j hj⟩ v h

#print axioms seed25PowerLft
#print axioms seed25PowerOpen
#print axioms seed25PowerLift
end Q473Plus.Effect.FiniteProof.Project19
