import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory

theorem flatStalkOverGeneric {X B : Scheme.{0}} [IsIntegral B]
    (f : X ⟶ B) (x : X) (hx : f x = genericPoint B) :
    (f.stalkMap x).hom.Flat := by
  apply RingHom.Flat.of_isField
  change IsField (B.presheaf.stalk (f x))
  rw [hx]
  change IsField B.functionField
  exact Field.toIsField _

#print axioms flatStalkOverGeneric
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
