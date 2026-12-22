import Q473Plus.Effect.SchemeCitations
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory
variable {Y : Scheme.{0}} [IsIntegral Y]

set_option backward.isDefEq.respectTransparency.types false in
theorem normal_chart_of_stalks
    (normal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (U : Y.Opens) (hU : IsAffineOpen U) (hne : Nonempty U) :
    IsIntegrallyClosed Γ(Y,U) := by
  let (x : PrimeSpectrum Γ(Y,U)) : Algebra Γ(Y,U) (Y.presheaf.stalk (hU.fromSpec x)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨hU.fromSpec x, (hU.isoSpec.inv x).2⟩
  have loc (P : Ideal Γ(Y,U)) [hP : P.IsMaximal] : IsLocalization.AtPrime (Y.presheaf.stalk (hU.fromSpec ⟨P,hP.isPrime⟩)) P :=
    hU.isLocalization_stalk' ⟨P, hP.isPrime⟩ (hU.isoSpec.inv _).2
  exact @IsIntegrallyClosed.of_isLocalization_maximal Γ(Y,U) _
    (fun P hP => Y.presheaf.stalk (hU.fromSpec ⟨P,hP.isPrime⟩))
    _ _ loc _ (fun _ _ => normal _)

theorem normal_chart_of_smooth {K : Type} [Field K] (π : Y ⟶ Spec (.of K)) [Smooth π]
    (refs : SchemeCitations) (U : Y.Opens) (hU : IsAffineOpen U) (hne : Nonempty U) :
    IsIntegrallyClosed Γ(Y,U) :=
  refs.normal π U hU

theorem normal_chart_of_regular
    (regular : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (regularNormal : ∀ (R : Type) [CommRing R] [IsDomain R] [IsRegularLocalRing R],
      IsIntegrallyClosed R) :
    ∀ U : Y.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(Y,U) := by
  apply normal_chart_of_stalks
  intro y
  have := regular y
  exact regularNormal _
end Q473Plus.Effect.Payload
