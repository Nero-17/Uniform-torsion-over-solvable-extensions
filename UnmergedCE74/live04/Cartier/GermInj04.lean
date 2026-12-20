import ChartLocalization

open AlgebraicGeometry

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem germ_inj04 {X : Scheme.{0}} (U : X.affineOpens)
    (s : Γ(X, U.1)) (hs : Function.Injective (fun a => s * a))
    (x : X) (hx : x ∈ U.1) :
    Function.Injective (fun a : X.presheaf.stalk x =>
      X.presheaf.germ U.1 x hx s * a) := by
  letI : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U.1)
  letI : IsLocalization (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, hx⟩
  exact chart_regular_localization (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) s hs

end Cartier473
