import AtlasPowerBase

namespace Q473.Strata
open Q473Plus Q473Plus.Effect Q473Plus.Effect.Payload
open Q473Plus.Effect.Payload.GeometricFamily
open Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory

theorem componentDim65 {X : Type*} [TopologicalSpace X]
    (S : Finset (Set X)) (U : Set X) (ho : IsOpen U) (d : ℕ)
    (parent : topologicalKrullDim X < d)
    (irr : ∀ C ∈ S, IrreducibleSpace ↥C)
    (hit : ∀ C ∈ S, topologicalKrullDim ↥C < d.pred ∨ (C ∩ U).Nonempty) :
    ∀ C ∈ S, topologicalKrullDim ↥(Subtype.val ⁻¹' Uᶜ : Set ↥C) < d.pred := by
  intro C hC
  rcases hit C hC with small | ⟨x, hx, hu⟩
  · exact lt_of_le_of_lt Topology.IsInducing.subtypeVal.topologicalKrullDim_le small
  · letI : IrreducibleSpace ↥C := irr C hC
    have bound : topologicalKrullDim ↥C < d :=
      lt_of_le_of_lt Topology.IsInducing.subtypeVal.topologicalKrullDim_le parent
    have op : IsOpen (Subtype.val ⁻¹' U : Set ↥C) :=
      ho.preimage continuous_subtype_val
    have weak : topologicalKrullDim ↥C ≤ d.pred := by
      unfold topologicalKrullDim at bound ⊢
      have bounds := Order.krullDim_lt_coe_iff.mp bound
      unfold Order.krullDim
      exact iSup_le fun l => Nat.cast_le.mpr (Nat.le_pred_of_lt (bounds l))
    exact complement_dim_lt weak op ⟨⟨x, hx⟩, hu⟩

end Q473.Strata
