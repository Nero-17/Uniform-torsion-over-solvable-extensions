import ActualComponentTree68
import Q473StrataInnerInducing72

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry CategoryTheory MvPolynomial Strat22 Topology TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
variable {K B T : Type} [Field K]

theorem innerFibreLive72 (E : List (MvPolynomial (B ⊕ T) K))
    (b q g : MvPolynomial (B ⊕ T) K)
    (j : (chartFamily (b :: E) (q*g)).X ⟶ (chartFamily E g).X)
    (hj : IsInducing j)
    (sq : j ≫ (chartFamily E g).π = (chartFamily (b :: E) (q*g)).π)
    (D : Set ↥(chartFamily E g).X) (op : IsOpen D)
    (avoid : ∀ y, j y ∉ D)
    (hits : let G := chartFamily E g
            let C := chartFamily (b :: E) (q*g)
            ∀ y : C.X,
              let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {C.π y}))
              NoetherianSpace F ∧ ∀ Z ∈ irreducibleComponents F,
                (size G).1.pred ≤ topologicalKrullDim ↥Z →
                ∃ z ∈ Z, z.val.val ∈ D) :
    let G := chartFamily E g
    let C := chartFamily (b :: E) (q*g)
    ∀ y : C.X, ∃ u ∈ G.base,
      let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {u}))
      let H := ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {C.π y}))
      NoetherianSpace F ∧ ∃ W : Set F, IsOpen W ∧
        (∀ Z ∈ irreducibleComponents F,
          (size G).1.pred ≤ topologicalKrullDim ↥Z → (Z ∩ W).Nonempty) ∧
        ∃ f : H → ↥(Wᶜ : Set F), IsInducing f := by
  intro G C y
  have comm : ∀ z : C.X, G.π (j z) = C.π z :=
    fun z => congrArg (fun t : C.X ⟶ G.B => t z) sq
  have mem : C.π y ∈ G.base :=
    subset_closure (show C.π y ∈ Set.range G.π from ⟨j y,comm y⟩)
  let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {C.π y}))
  let H := ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {C.π y}))
  let W : Set F := (fun z => z.val.val) ⁻¹' D
  have ow : IsOpen W := op.preimage (continuous_subtype_val.comp continuous_subtype_val)
  let f : H → F := fun z =>
    ⟨⟨j z.val.val,(comm z.val.val).trans (show C.π z.val.val = C.π y from z.val.property)⟩,
      Set.mem_univ _⟩
  have hf : IsInducing f := by
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    exact hj.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
  refine ⟨C.π y,mem,(hits y).1,W,ow,?_,fun z => ⟨f z,avoid z.val.val⟩,?_⟩
  · intro Z hZ large
    obtain ⟨z,hz,hd⟩ := (hits y).2 Z hZ large
    exact ⟨z,hz,hd⟩
  · apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    exact hf

#print axioms innerFibreLive72
end Q473Plus.Effect.FiniteProof.Strat23Support
