import ActualClosedFrameNative48
open Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.Division
namespace Q473Plus.Lie.Grid.Model
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : Type} [Group G] (B : AbelianVariety k)
    [DistribMulAction G (B.sections (CMBasePoint k))]

noncomputable def actionDifference48 (u : GroundMap B B) : GroundMap B B where
  app T := u.app T - AddMonoidHom.id _
  natural := by
    intro S T v x
    change u.app S (B.restrict v x) - B.restrict v x = B.restrict v (u.app T x - x)
    rw [map_sub, u.natural]

theorem closed_frame_faithful_native48 [Finite G]
    (layers : ∀ D : AbelianVariety k,
      LayerCoordinates 3 (Fin (2*D.dim)) (D.sections (CMBasePoint k)))
    (u : G → GroundMap B B)
    (realize : ∀ g x, (u g).app (CMBasePoint k) x = g • x)
    (faithful : ∀ g : G, (∀ x : B.sections (CMBasePoint k), g • x = x) → g = 1) :
    Function.Injective (fun g : G => fun v => g • layerPoint (layers B) 1 v) := by
  intro g h e
  apply Eq.symm
  apply inv_mul_eq_one.mp
  apply faithful
  refine actual_closed_frame_native48 B layers (h⁻¹ * g) (isOfFinOrder_of_finite _)
    (actionDifference48 B (u (h⁻¹ * g))) ?_ ?_
  · intro x
    change (u (h⁻¹ * g)).app (CMBasePoint k) x - x = _
    rw [realize]
  · intro v
    have ev : g • layerPoint (layers B) 1 v = h • layerPoint (layers B) 1 v := congrFun e v
    rw [mul_smul, ev, inv_smul_smul]

#print axioms closed_frame_faithful_native48
end Q473Plus.Lie.Grid.Model
