import HilbertReal24Shear
import Mathlib.AlgebraicGeometry.Morphisms.Proper

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem graph24_proper {G P S : Scheme.{0}}
    (p : G ⟶ P) (r : G ⟶ S) (q : P ⟶ S)
    [IsProper r] [IsSeparated q] (comm : p ≫ q = r) : IsProper p := by
  subst r
  exact IsProper.of_comp p q

theorem graph24_closed_baseChange {G P S T : Scheme.{0}}
    (p : G ⟶ P) (r : G ⟶ S) (q : P ⟶ S)
    [IsProper r] [IsSeparated q] (comm : p ≫ q = r) (u : T ⟶ P) :
    UniversallyClosed (pullback.snd p u) := by
  have hp : IsProper p := graph24_proper p r q comm
  infer_instance

theorem shear24_proper {X S : Scheme.{0}} (h : X ⟶ S) [IsProper h]
    (a : pullback h h ⟶ X) (ha : a ≫ h = pullback.fst h h ≫ h) :
    IsProper (hilbertShear h a ha) :=
  graph24_proper _ (pullback.fst h h) (pullback.fst h h) (hilbertShear_fst h a ha)

theorem shear24_closed_baseChange {X S T : Scheme.{0}} (h : X ⟶ S) [IsProper h]
    (a : pullback h h ⟶ X) (ha : a ≫ h = pullback.fst h h ≫ h)
    (u : T ⟶ pullback h h) :
    UniversallyClosed (pullback.snd (hilbertShear h a ha) u) :=
  graph24_closed_baseChange _ (pullback.fst h h) (pullback.fst h h)
    (hilbertShear_fst h a ha) u

end Q473Plus.Effect.Payload.HilbertGroup
