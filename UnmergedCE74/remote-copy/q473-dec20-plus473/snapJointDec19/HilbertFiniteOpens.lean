import HilbertFamily
import HilbertTopProjection

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1800000

theorem hilbertFiniteOpens (X : Scheme.{0}) [CompactSpace X] :
    ∃ s : Finset X.Opens, (∀ U ∈ s, IsAffineOpen U ∧ Nonempty U) ∧
      ∀ x : X, ∃ U ∈ s, x ∈ U := by
  classical
  have h (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
      (TopologicalSpace.Opens.mem_top x)
    exact ⟨U,hU,hx⟩
  choose U aff mem using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩)
  refine ⟨s.image U, ?_, ?_⟩
  · intro V hV
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hV
    exact ⟨aff x,⟨⟨x,mem x⟩⟩⟩
  · intro x
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨U y, Finset.mem_image.mpr ⟨y,hy,rfl⟩,hxy⟩

#print axioms hilbertFiniteOpens
end Q473Plus.Effect.FiniteProof.Project19
