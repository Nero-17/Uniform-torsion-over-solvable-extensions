import Q473Plus.Effect.GroundRank
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety CornerTransport

theorem ground_order_coordinates (comparison : IntegralComparison)
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) :
    ∃ k ≤ 4*A.dim^2, Nonempty (Coordinates (1 : groundOrder A) k) := by
  obtain ⟨free,finite,bound⟩ := ground_free_rank comparison A
  let E : ideal (1 : groundOrder A) ≃+ ↥(groundOrder A) := {
    toFun := fun x => x.val
    invFun := fun x => ⟨x,show (1 : groundOrder A) * x = x from one_mul x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }
  let b := Module.finBasis ℤ ↥(groundOrder A)
  exact ⟨_,bound.trans (by ring_nf; exact le_rfl),
    ⟨coordinates (E.trans b.equivFun.toAddEquiv) (one_mul _)⟩⟩
end Q473Plus.Effect.RankTables
