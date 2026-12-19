import Q473Plus.Effect.SmoothGraphIso
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem closed_graph_projection_proper {X Y Z S : Scheme.{0}} (f : X ⟶ Y)
    (π : Y ⟶ S) (p : Z ⟶ S) [IsProper p]
    (i : X ⟶ pullback π p) [IsClosedImmersion i]
    (e : i ≫ pullback.fst π p = f) : IsProper f := by
  rw [← e]
  infer_instance
end Q473Plus.Effect.Payload
