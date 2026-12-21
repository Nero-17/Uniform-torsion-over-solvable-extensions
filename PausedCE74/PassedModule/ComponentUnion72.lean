import ComponentUniform68
import ActualComponentTree68

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked Strat22 Topology TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem componentUnionHit72 {X : Type*} [TopologicalSpace X]
    {I : Type*} (V : I → Set X) (d : ℕ)
    (hit : ∀ A ∈ irreducibleComponents X, d.pred ≤ topologicalKrullDim ↥A →
      ∃ i, (A ∩ V i).Nonempty) :
    ∀ A ∈ irreducibleComponents X, d.pred ≤ topologicalKrullDim ↥A →
      (A ∩ ⋃ i, V i).Nonempty := by
  intro A ha hd
  obtain ⟨i,x,hx,hv⟩ := hit A ha hd
  exact ⟨x,hx,Set.mem_iUnion.mpr ⟨i,hv⟩⟩

theorem componentUnionDim72 {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {I : Type*} (V : I → Set X) (op : ∀ i, IsOpen (V i)) (d : ℕ)
    (parent : topologicalKrullDim X < d)
    (hit : ∀ A ∈ irreducibleComponents X, d.pred ≤ topologicalKrullDim ↥A →
      ∃ i, (A ∩ V i).Nonempty) :
    topologicalKrullDim ↥((⋃ i, V i)ᶜ : Set X) < d.pred :=
  Q473.Strata.componentUniform68 _ (isOpen_iUnion op) d parent
    (fun A ha h => componentUnionHit72 V d hit A ha (le_of_not_gt h))

theorem componentUnionTree72 {K : Type} [Field K] {G C : GeometricFamily K}
    (p : Good G) (c : Good C) (hr : 0 < (size G).1)
    (live : ∀ x : C.X, ∃ b ∈ G.base,
      let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b}))
      let D := ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {C.π x}))
      NoetherianSpace F ∧ ∃ (n : ℕ) (V : Fin n → Set F), (∀ i, IsOpen (V i)) ∧
        (∀ A ∈ irreducibleComponents F, (size G).1.pred ≤ topologicalKrullDim ↥A →
          ∃ i, (A ∩ V i).Nonempty) ∧
        ∃ f : D → F, IsInducing f ∧ ∀ z i, f z ∉ V i) :
    Prod.Lex (· < ·) (· < ·) (size C) (size G) := by
  apply actualComponentTree68 p c hr
  intro x
  obtain ⟨b,hb,noeth,n,V,op,hit,f,hf,avoid⟩ := live x
  refine ⟨b,hb,noeth,⋃ i, V i,isOpen_iUnion op,componentUnionHit72 V (size G).1 hit,?_⟩
  refine ⟨fun z => ⟨f z,fun h => ?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact avoid z i hi
  · apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    exact hf

end Q473Plus.Effect.FiniteProof.Strat23Support
