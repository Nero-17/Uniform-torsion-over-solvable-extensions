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

def HitFibreNative17 (G C : GeometricFamily K) (p : C.X ⟶ G.B) (D : Set ↥G.X) : Prop :=
  
            ∀ y : C.X,
              let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {p y}))
              NoetherianSpace F ∧ ∀ Z ∈ irreducibleComponents F,
                (size G).1.pred ≤ topologicalKrullDim ↥Z →
                ∃ z ∈ Z, z.val.val ∈ D

def OutFibreNative17 (G C : GeometricFamily K) (p : C.X ⟶ G.B) : Prop :=
  
    ∀ y : C.X, ∃ u ∈ G.base,
      let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {u}))
      let H := ↥(Subtype.val ⁻¹' C.total : Set ↥(p ⁻¹' {p y}))
      NoetherianSpace F ∧ ∃ W : Set F, IsOpen W ∧
        (∀ Z ∈ irreducibleComponents F,
          (size G).1.pred ≤ topologicalKrullDim ↥Z → (Z ∩ W).Nonempty) ∧
        ∃ f : H → ↥(Wᶜ : Set F), IsInducing f

private theorem familyFibreLive72 (G C : GeometricFamily K)
    (p : C.X ⟶ G.B) (j : C.X ⟶ G.X) (hj : IsInducing j)
    (sq : j ≫ G.π = p)
    (total : ∀ z : C.X, j z ∈ G.total)
    (base : Set.range G.π ⊆ G.base)
    (D : Set ↥G.X) (op : IsOpen D) (avoid : ∀ y, j y ∉ D)
    (hits :
            ∀ y : C.X,
              let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {p y}))
              NoetherianSpace F ∧ ∀ Z ∈ irreducibleComponents F,
                (size G).1.pred ≤ topologicalKrullDim ↥Z →
                ∃ z ∈ Z, z.val.val ∈ D) :
    ∀ y : C.X, ∃ u ∈ G.base,
      let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {u}))
      let H := ↥(Subtype.val ⁻¹' C.total : Set ↥(p ⁻¹' {p y}))
      NoetherianSpace F ∧ ∃ W : Set F, IsOpen W ∧
        (∀ Z ∈ irreducibleComponents F,
          (size G).1.pred ≤ topologicalKrullDim ↥Z → (Z ∩ W).Nonempty) ∧
        ∃ f : H → ↥(Wᶜ : Set F), IsInducing f := by
  intro y
  have comm : ∀ z : C.X, G.π (j z) = p z :=
    fun z => congrArg (fun t : C.X ⟶ G.B => t z) sq
  have mem : p y ∈ G.base := base ⟨j y, comm y⟩
  let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {p y}))
  have aux := restrictedFibre72 (fun x : G.X => G.π x) (fun z : C.X => p z)
    G.total C.total (fun z : C.X => j z) hj comm total
    D op avoid (p y)
    (fun Z : Set F => Z ∈ irreducibleComponents F ∧
      (size G).1.pred ≤ topologicalKrullDim ↥Z)
    (fun Z h => (hits y).2 Z h.1 h.2)
  obtain ⟨W, ow, meets, emb⟩ := aux
  exact ⟨p y, mem, (hits y).1, W, ow, fun Z hZ d => meets Z ⟨hZ, d⟩, emb⟩

theorem innerFibreLive72 (E : List (MvPolynomial (B ⊕ T) K))
    (b q g : MvPolynomial (B ⊕ T) K)
    (j : (chartFamily (b :: E) (q*g)).X ⟶ (chartFamily E g).X)
    (hj : IsInducing j)
    (sq : j ≫ (chartFamily E g).π = (chartFamily (b :: E) (q*g)).π)
    (D : Set ↥(chartFamily E g).X) (op : IsOpen D)
    (avoid : ∀ y, j y ∉ D)
    (hits : HitFibreNative17 (chartFamily E g) (chartFamily (b :: E) (q*g))
      (chartFamily (b :: E) (q*g)).π D) :
    OutFibreNative17 (chartFamily E g) (chartFamily (b :: E) (q*g))
      (chartFamily (b :: E) (q*g)).π := by
  exact familyFibreLive72 (chartFamily E g) (chartFamily (b :: E) (q*g))
    (chartFamily (b :: E) (q*g)).π j hj sq
    (fun _ => Set.mem_univ _) subset_closure D op avoid hits

#print axioms innerFibreLive72
end Q473Plus.Effect.FiniteProof.Strat23Support
