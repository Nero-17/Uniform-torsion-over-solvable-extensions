import ActualComponentTree68
import Q473StrataInnerInducing72

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry CategoryTheory MvPolynomial Strat22 Topology TopologicalSpace
set_option maxHeartbeats 3600000
variable {K B T : Type} [Field K]

private theorem restrictedFibre72 {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → S) (q : Y → S) (A : Set X) (B' : Set Y)
    (j : Y → X) (hj : IsInducing j) (comm : ∀ z, p (j z) = q z)
    (total : ∀ z, j z ∈ A) (D : Set X) (op : IsOpen D) (avoid : ∀ z, j z ∉ D)
    (u : S)
    (P : Set ↥(Subtype.val ⁻¹' A : Set ↥(p ⁻¹' {u})) → Prop)
    (hits : ∀ Z, P Z → ∃ z ∈ Z, z.val.val ∈ D) :
    let F := ↥(Subtype.val ⁻¹' A : Set ↥(p ⁻¹' {u}))
    let H := ↥(Subtype.val ⁻¹' B' : Set ↥(q ⁻¹' {u}))
    ∃ W : Set F, IsOpen W ∧ (∀ Z, P Z → (Z ∩ W).Nonempty) ∧
      ∃ f : H → ↥(Wᶜ : Set F), IsInducing f := by
  intro F H
  let W : Set F := (fun z : F => z.val.val) ⁻¹' D
  have ow : IsOpen W := op.preimage (continuous_subtype_val.comp continuous_subtype_val)
  let f : H → F := fun z =>
    ⟨⟨j z.val.val, (comm z.val.val).trans (show q z.val.val = u from z.val.property)⟩,
      total z.val.val⟩
  have hf : IsInducing f := by
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    exact hj.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
  refine ⟨W, ow, ?_, fun z => ⟨f z, avoid z.val.val⟩, ?_⟩
  · intro Z hZ
    obtain ⟨z, hz, hd⟩ := hits Z hZ
    exact ⟨z, hz, hd⟩
  · apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    exact hf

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
  have aux := restrictedFibre72 (fun x : G.X => G.π x) (fun z : C.X => C.π z)
    G.total C.total (fun z : C.X => j z) hj comm (fun _ => Set.mem_univ _)
    D op avoid (C.π y)
    (fun Z : Set F => Z ∈ irreducibleComponents F ∧
      (size G).1.pred ≤ topologicalKrullDim ↥Z)
    (fun Z h => (hits y).2 Z h.1 h.2)
  obtain ⟨W, ow, meets, emb⟩ := aux
  exact ⟨C.π y, mem, (hits y).1, W, ow, fun Z hZ d => meets Z ⟨hZ, d⟩, emb⟩

#print axioms innerFibreLive72
end Q473Plus.Effect.FiniteProof.Strat23Support
