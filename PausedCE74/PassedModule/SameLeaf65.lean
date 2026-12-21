import AtlasPowerBase
import SearchPath
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem closureNewPointEmpty65 {X B : Type*} [TopologicalSpace B]
    (p : X → B) (T : Set X) (b : B) (hb : b ∈ closure (p '' T) \ (p '' T)) :
    IsEmpty ↥(Subtype.val ⁻¹' T : Set ↥(p ⁻¹' {b})) :=
  ⟨fun z => hb.2 ⟨z.val.val,z.property,z.val.property⟩⟩

theorem finiteTestedLeafCount65 {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ b : Ranked K, ∀ n, Option (SeedAtlas b n))
    (x : BranchPath) (n i : ℕ)
    (S : Finset (pathFamily root A x).family.B.Opens)
    (N : (pathFamily root A x).family.B.Opens → ℕ) (d : ℕ)
    (cover : ∀ y : (pathFamily root A x).family.B,
      inv ((pathFamily root A x).family.powers.q 0) y ∈
        (atlasStage A (pathFamily root A x) n i).V 0 ↔ ∃ U ∈ S, y ∈ U)
    (anchor : ∀ b, (pathFamily root A x).family.valid b → ↥(pathFamily root A x).family.B)
    (inside : ∀ U ∈ S, ∀ b (h : (pathFamily root A x).family.valid b),
      anchor b h ∈ U → ∀ m : ℕ, Nonempty (Fin m ↪ (pathFamily root A x).family.points b) → m ≤ N U)
    (outside : ∀ b (h : (pathFamily root A x).family.valid b),
      inv ((pathFamily root A x).family.powers.q 0) (anchor b h) ∉
        (atlasStage A (pathFamily root A x) n i).V 0 →
      ∃ z, (pathFamily root A (descendPath x n i none)).family.valid z ∧
        Nonempty ((pathFamily root A x).family.points b ↪
          (pathFamily root A (descendPath x n i none)).family.points z))
    (closedBound : ∀ z, (pathFamily root A (descendPath x n i none)).family.valid z →
      ∀ m : ℕ, Nonempty (Fin m ↪ (pathFamily root A (descendPath x n i none)).family.points z) →
        m ≤ d) :
    ∀ b, (pathFamily root A x).family.valid b →
      ∀ m : ℕ, Nonempty (Fin m ↪ (pathFamily root A x).family.points b) → m ≤ max d (S.sup N) := by
  classical
  rintro b h m ⟨v⟩
  by_cases hy : inv ((pathFamily root A x).family.powers.q 0) (anchor b h) ∈
      (atlasStage A (pathFamily root A x) n i).V 0
  · obtain ⟨U,hU,mem⟩ := (cover _).mp hy
    have le : N U ≤ S.sup N := Finset.le_sup (f := N) hU
    exact (inside U hU b h mem m ⟨v⟩).trans (le.trans (le_max_right _ _))
  · obtain ⟨z,hz,⟨j⟩⟩ := outside b h hy
    exact (closedBound z hz m ⟨v.trans j⟩).trans (le_max_left _ _)

#print axioms closureNewPointEmpty65
#print axioms finiteTestedLeafCount65
end Q473Plus.Effect.FiniteProof
