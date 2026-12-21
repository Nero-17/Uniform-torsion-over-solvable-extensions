import Q473StrataBadClosure

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false

theorem exceptionPathBadLift {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (x : BranchPath) (n i : ℕ)
    (ok : atlasTest A (pathFamily root A x) n i = true)
    (ha : AtlasLocal (pathFamily root A x))
    (V : (pathFamily root A x).family.B.Opens)
    (sub : (atlasStage A (pathFamily root A x) n i).V 0 ⊆
      (pathFamily root A x).family.powers.q 0 ⁻¹' (V : Set ↥(pathFamily root A x).family.B))
    (bad : Set ↥(pathFamily root A x).family.B)
    (outside : Disjoint bad (V : Set ↥(pathFamily root A x).family.B))
    {b : Spec (CommRingCat.of K) ⟶ (pathFamily root A x).family.B}
    (hb : (pathFamily root A x).family.valid b)
    (mem : b (IsLocalRing.closedPoint K) ∈ closure bad)
    {k : ℕ} (e : Fin k ↪ (pathFamily root A x).family.points b) :
    (pathFamily root A (descendPath x n i none)).family.occurs k := by
  obtain ⟨cover, _, eq, _⟩ :=
    exceptionPathBadClosure root A x n i ok ha V sub bad outside
  rw [eq]
  exact (pathFamily root A x).family.closedRebaseOccurs _ hb (cover mem) e

end Q473Plus.Effect.FiniteProof
