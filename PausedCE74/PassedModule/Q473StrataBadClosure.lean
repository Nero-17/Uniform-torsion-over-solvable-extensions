import Q473StrataExceptionActualOpen
import Q473StrataExceptionPathCover

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false

theorem exceptionPathBadClosure {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (x : BranchPath) (n i : ℕ)
    (ok : atlasTest A (pathFamily root A x) n i = true)
    (ha : AtlasLocal (pathFamily root A x))
    (V : (pathFamily root A x).family.B.Opens)
    (sub : (atlasStage A (pathFamily root A x) n i).V 0 ⊆
      (pathFamily root A x).family.powers.q 0 ⁻¹' (V : Set ↥(pathFamily root A x).family.B))
    (bad : Set ↥(pathFamily root A x).family.B)
    (outside : Disjoint bad (V : Set ↥(pathFamily root A x).family.B)) :
    let a := pathFamily root A x
    let s := atlasStage A a n i
    let U := inv (a.family.powers.q 0) ⁻¹' s.V 0
    let c := pathFamily root A (descendPath x n i none)
    closure bad ⊆ Uᶜ ∧ closure bad ≠ Set.univ ∧
      c.family = a.family.closedRebase
        (a.residualBase s.V ((atlasStage_sound A a n i ok).op 0 (Nat.zero_le n)).1) ∧
      AtlasLocal c ∧ c.r = a.r ∧ c.d = a.d.pred := by
  intro a s U c
  obtain ⟨op, ⟨y, hy⟩, _⟩ := exceptionActualOpen root A x n i ok ha
  obtain ⟨cover, rest⟩ := exceptionPathCover root A x n i ok ha V sub
  have h : closure bad ⊆ Uᶜ :=
    closure_minimal (fun _ hb => cover (fun hv => Set.disjoint_left.mp outside hb hv))
      op.isClosed_compl
  refine ⟨h, ?_, rest⟩
  intro e
  exact h (show y ∈ closure bad by rw [e]; exact Set.mem_univ _) hy

theorem exceptionPathBadSpecializes {X : Type} [TopologicalSpace X]
    {bad U : Set X} (h : closure bad ⊆ Uᶜ) {x y : X}
    (hx : x ∈ bad) (hy : y ∈ closure ({x} : Set X)) : y ∉ U :=
  h (closure_mono (Set.singleton_subset_iff.mpr hx) hy)

end Q473Plus.Effect.FiniteProof
