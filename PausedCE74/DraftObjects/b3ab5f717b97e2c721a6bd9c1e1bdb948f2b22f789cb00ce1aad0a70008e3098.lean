import Inj05
import ChartColon
import Cartier473Support
import Cartier473Regular

open AlgebraicGeometry

namespace Cartier473

theorem dense06_injective {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    (H : X.IdealSheafData)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X))
    (U : X.affineOpens) (s : Γ(X, U.1)) (eq : H.ideal U = Ideal.span {s}) :
    Function.Injective (fun a => s * a) := by
  apply inj05 U.1 s
  exact germ_mul_injective_of_dense_units X U.1 s _ (dense_off_support X H avoids)
    (unit_off_support X H U s eq)

theorem dense06_colon {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    (H : X.IdealSheafData)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X))
    (U : X.affineOpens) {R : Type*} [CommRing R] (J : Ideal R) (h : R)
    (e : (R ⧸ J) ≃+* Γ(X, U.1))
    (eq : H.ideal U = Ideal.span {e (Ideal.Quotient.mk J h)}) :
    {x : R | h * x ∈ J} = (J : Set R) := by
  apply (chart_colon_eq_iff_injective J h).mpr
  intro a b hab
  apply e.injective
  apply dense06_injective H avoids U (e (Ideal.Quotient.mk J h)) eq
  change Ideal.Quotient.mk J h * a = Ideal.Quotient.mk J h * b at hab
  simpa only [map_mul] using congrArg e hab

end Cartier473
