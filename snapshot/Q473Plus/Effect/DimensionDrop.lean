import Q473Plus.Effect.PowerProjection
import Q473Plus.Effect.Family
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry TopologicalSpace Order Topology
theorem complement_dim_lt {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]
    {r : ℕ} (dim : topologicalKrullDim T ≤ r) {U : Set T} (op : IsOpen U) (ne : U.Nonempty) :
    topologicalKrullDim ↥(Uᶜ : Set T) < r := by
  apply krullDim_lt_coe_iff.mpr
  intro l
  let f := IrreducibleCloseds.map (Subtype.val : ↥(Uᶜ : Set T) → T) continuous_subtype_val
  let q := l.map f (IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal)
  let full : IrreducibleCloseds T := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ T,isClosed_univ⟩
  have h : q.last < full := by
    refine lt_of_le_not_ge (show (q.last : Set T) ⊆ Set.univ from Set.subset_univ _) ?_
    intro e
    obtain ⟨x,hx⟩ := ne
    have mem := e (show x ∈ full from Set.mem_univ _)
    change x ∈ closure (Subtype.val '' (l.last : Set ↥(Uᶜ : Set T))) at mem
    exact (closure_minimal (Set.image_subset_iff.mpr (fun z _ => z.property)) op.isClosed_compl mem) hx
  have bound := (LTSeries.length_le_krullDim (q.snoc full h)).trans dim
  exact Nat.cast_le.mp bound

theorem fibre_dim_lt {T B : Type*} [TopologicalSpace T] (p : T → B) {b : B}
    [IrreducibleSpace ↥(p ⁻¹' {b})] {r : ℕ} (dim : topologicalKrullDim ↥(p ⁻¹' {b}) ≤ r)
    {U : Set T} (op : IsOpen U) (hit : b ∈ p '' U) :
    topologicalKrullDim ↥((Subtype.val ⁻¹' U : Set ↥(p ⁻¹' {b}))ᶜ) < r := by
  obtain ⟨x,hx,h⟩ := hit
  exact complement_dim_lt dim (op.preimage continuous_subtype_val) ⟨⟨x,h⟩,hx⟩
end Q473Plus.Effect.Payload
