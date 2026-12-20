import Mathlib
import Cartier473Standard

open CategoryTheory AlgebraicGeometry

namespace Cartier473

universe u

set_option backward.isDefEq.respectTransparency.types false in
theorem reduced_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Smooth f] [AlgebraicGeometry.IsIntegral Y] : AlgebraicGeometry.IsReduced X := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨U, _, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f x
  haveI : Nonempty U := ⟨⟨f x, e hx⟩⟩
  letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  haveI : Algebra.IsStandardSmooth Γ(Y, U) Γ(X, V) := hs
  haveI : _root_.IsReduced Γ(X, V) := reduced_of_standard Γ(Y, U) Γ(X, V)
  haveI : AlgebraicGeometry.IsReduced V := isReduced_of_isOpenImmersion hV.isoSpec.hom
  exact isReduced_of_injective (V.ι.stalkMap ⟨x, hx⟩).hom
    (asIso (V.ι.stalkMap ⟨x, hx⟩)).commRingCatIsoToRingEquiv.injective

end Cartier473
