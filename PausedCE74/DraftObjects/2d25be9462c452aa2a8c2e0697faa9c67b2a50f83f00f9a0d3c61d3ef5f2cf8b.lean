import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Cartier473

variable {X P : Scheme.{0}} (i : X ⟶ P) [IsClosedImmersion i] (U : P.affineOpens)

theorem closed_appLE_preimage :
    i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl = i.app U.1 := by
  simp [Scheme.Hom.appLE]

theorem closed_appLE_surjective :
    Function.Surjective (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom := by
  rw [closed_appLE_preimage]
  exact i.app_surjective U.1 U.2

theorem closed_appLE_ker :
    RingHom.ker (i.appLE U.1 (i ⁻¹ᵁ U.1) le_rfl).hom = i.ker.ideal U := by
  rw [closed_appLE_preimage]
  exact (i.ker_apply U).symm

end Cartier473
