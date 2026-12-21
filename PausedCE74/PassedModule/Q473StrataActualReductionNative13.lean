import Q473StrataSourceTreeNative12
import AtlasClosedRecurse
import AtlasAnyClosed
import AtlasBaseOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem actualSourceReductionNative13 {K : Type} [Field K] (a : Ranked K) (ha : AtlasLocal a) :
    ∃ c : Ranked K, c.r = a.r ∧ c.d = a.d ∧ AtlasLocal c ∧
      AlgebraicGeometry.IsReduced c.family.X ∧
      (∀ j, c.family.occurs j ↔ a.family.occurs j) ∧
      ∀ m, Tree c m → Tree a m := by
  let S : TopologicalSpace.Closeds a.family.X := ⊤
  let i := (vanishingIdeal S).subschemeι
  have all : Set.range i = Set.univ := by
    unfold i
    rw [range_subschemeι,coe_support_vanishingIdeal]
    rfl
  have lift : ∀ x : Spec (CommRingCat.of K) ⟶ a.family.X,
      ∃ y : Spec (CommRingCat.of K) ⟶ (vanishingIdeal S).subscheme, y ≫ i = x := by
    intro x
    apply closed_factor x i
    rw [all]
    exact Set.subset_univ _
  obtain ⟨c,eq,hr,hd⟩ := atlasClosedRank a i
  change c.family = a.family.sourcePullNative09 i at eq
  refine ⟨c,hr,hd,?_,?_,?_,fun m tm => sourcePullTreeNative12 a c i lift eq tm⟩
  · letI := ha.π
    letI := ha.compact
    letI : CompactSpace ↥(Set.range i) := isCompact_iff_compactSpace.mp i.isClosedEmbedding.isClosed_range.isCompact
    have cp : CompactSpace (vanishingIdeal S).subscheme :=
      i.isEmbedding.toHomeomorph.symm.compactSpace
    have good : (a.family.sourcePullNative09 i).FibreAt ℂ :=
      ha.good.immersion (G := a.family.sourcePullNative09 i) i
        (inferInstanceAs (IsImmersion i)) (𝟙 a.family.B)
        (Category.comp_id (i ≫ a.family.π)).symm
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [eq]; exact good
    · rw [eq]; exact ha.t
    · rw [eq]; exact inferInstanceAs (LocallyOfFiniteType (i ≫ a.family.π))
    · rw [eq]; exact cp
    · rw [eq]; exact ha.compactBase
    · rw [eq]; exact ha.base
    · rw [eq]; exact ha.total.pull i
    · rw [eq,hd]; exact ha.dim
  · rw [eq]
    exact vanishingSubscheme_reduced S
  · intro j
    rw [eq]
    exact a.family.sourcePullOccursNative09 i lift j

theorem reducedParentTreeNative13 {K : Type} [Field K] (a : Ranked K) (ha : AtlasLocal a)
    (solve : ∀ c : Ranked K, c.r = a.r → c.d = a.d → AtlasLocal c →
      AlgebraicGeometry.IsReduced c.family.X → ∃ m, Tree c m) :
    ∃ m, Tree a m := by
  obtain ⟨c,hr,hd,hc,red,_,back⟩ := actualSourceReductionNative13 a ha
  obtain ⟨m,tm⟩ := solve c hr hd hc red
  exact ⟨m,back m tm⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

