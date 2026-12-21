import GenericComponentDrop90
import ComponentUniform68
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem genericResidual90 {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p] [QuasiCompact p]
    [NoetherianSpace X] [CompactSpace B] [QuasiSeparatedSpace B]
    [NoetherianSpace ↥(pullback p (B.fromSpecStalk (genericPoint B)))]
    (parent : B.Opens) (mem : genericPoint B ∈ parent) (d : ℕ)
    (hit : ∀ C : ↥(irreducibleComponents ↥(pullback p (B.fromSpecStalk (genericPoint B)))),
      ¬ topologicalKrullDim ↥C.val < d.pred →
      C.property.1.genericPoint ∈ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus) :
    let Y := pullback p (B.fromSpecStalk (genericPoint B))
    topologicalKrullDim ↥Y < d →
    topologicalKrullDim ↥((pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹'
      ((p.smoothLocus : Set X)ᶜ) : Set ↥Y) < d.pred := by
  intro Y bound
  obtain ⟨U,_,inside,drop⟩ := genericComponentDrop90 p parent mem d hit bound
  let Z : Set ↥Y := (pullback.fst p (B.fromSpecStalk (genericPoint B))) ⁻¹'
    ((p.smoothLocus : Set X)ᶜ)
  let f : ↥Z → ↥(Uᶜ : Set ↥Y) := fun z => ⟨z.val,fun hz => z.property (inside z.val hz)⟩
  have hf : Topology.IsInducing f := by
    apply (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).mp
    exact Topology.IsInducing.subtypeVal
  exact lt_of_le_of_lt hf.topologicalKrullDim_le drop
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
