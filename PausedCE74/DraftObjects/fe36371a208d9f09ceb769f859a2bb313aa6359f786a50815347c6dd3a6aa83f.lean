import Q473StrataReviewZ
import ComponentUniform68
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem genericComponentDrop90 {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] [QuasiCompact p]
    [NoetherianSpace X] [CompactSpace B] [QuasiSeparatedSpace B]
    [NoetherianSpace ↥(pullback p (B.fromSpecStalk (genericPoint B)))]
    (parent : B.Opens) (mem : genericPoint B ∈ parent) (d : ℕ)
    (hit : ∀ C : ↥(irreducibleComponents ↥(pullback p (B.fromSpecStalk (genericPoint B)))),
      ¬ topologicalKrullDim ↥C.val < d.pred →
      C.property.1.genericPoint ∈ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus) :
    let Y := pullback p (B.fromSpecStalk (genericPoint B))
    topologicalKrullDim ↥Y < d →
    ∃ U : Set ↥Y, IsOpen U ∧
      (∀ y ∈ U, pullback.fst p (B.fromSpecStalk (genericPoint B)) y ∈ p.smoothLocus) ∧
      topologicalKrullDim ↥(Uᶜ : Set ↥Y) < d.pred := by
  intro Y bound
  obtain ⟨V,W,memW,sub,sm,live,_,_⟩ := shrinkActualComponents86 p parent mem d hit
  let f := pullback.fst p (B.fromSpecStalk (genericPoint B))
  let U : Set ↥Y := ⋃ i, f ⁻¹' ((V i : Set X) ∩ p ⁻¹' (W : Set B))
  have op : IsOpen U := isOpen_iUnion fun i =>
    ((V i).isOpen.inter (W.isOpen.preimage p.continuous)).preimage f.continuous
  refine ⟨U,op,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    let z : ↥(V i) := ⟨f y,hi.1⟩
    have hz : z ∈ ((V i).ι ≫ p).smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr (sm i)]
      exact TopologicalSpace.Opens.mem_top z
    rw [← Scheme.Hom.preimage_smoothLocus_eq] at hz
    exact hz
  · apply Q473.Strata.componentUniform68 U op d bound
    intro C hc high
    let i : {C : ↥(irreducibleComponents ↥Y) // ¬ topologicalKrullDim ↥C.val < d.pred} :=
      ⟨⟨C,hc⟩,high⟩
    have memC : hc.1.genericPoint ∈ C := by
      rw [← hc.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ hc)]
      exact subset_closure (Set.mem_singleton _)
    exact ⟨_,memC,Set.mem_iUnion.mpr ⟨i,live i⟩⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
