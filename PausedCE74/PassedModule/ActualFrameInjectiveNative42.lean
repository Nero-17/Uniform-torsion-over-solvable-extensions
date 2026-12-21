import ActualComponentDimensionNative42

namespace Q473Plus.Lie.Grid.Model
open Q473.DepthBridge Q473.PrimeBridge

theorem actual_frame_injective_native42
    {G X : Type} [Group G] [Finite G] [AddCommGroup X] [DistribMulAction G X]
    {a : ℕ} (E : LayerCoordinates 3 (Fin (2*a)) X)
    (proper : ∀ g : G, g ≠ 1 → ∃ r < a, ∃ (B : AddSubgroup X)
        (_ : LayerCoordinates 3 (Fin (2*r)) B) (m : ℕ)
        (component : {x : X // g • x = x} → Fin m),
          ∀ x y, component x = component y → x.val - y.val ∈ B) :
    Function.Injective (fun g : G => fun v => g • layerPoint E 1 v) := by
  intro g h eq
  by_contra ne
  have hn : h⁻¹ * g ≠ 1 := fun e => ne (inv_mul_eq_one.mp e).symm
  obtain ⟨r,hr,B,F,m,c,hc⟩ := proper _ hn
  apply (Nat.not_le.mpr hr)
  refine actual_component_dimension_native42 E F B.subtype (fun _ _ e => Subtype.ext e) (h⁻¹ * g)
    (isOfFinOrder_of_finite _) ?_ c ?_
  · intro v
    have e : g • layerPoint E 1 v = h • layerPoint E 1 v := congrFun eq v
    rw [mul_smul, e, inv_smul_smul]
  · intro x y he
    exact ⟨⟨_, hc x y he⟩, rfl⟩

#print axioms actual_frame_injective_native42
end Q473Plus.Lie.Grid.Model
