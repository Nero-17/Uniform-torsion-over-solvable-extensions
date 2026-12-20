import ChartQuotient

open AlgebraicGeometry CategoryTheory

namespace Cartier473

variable {X P : Scheme.{0}}

set_option backward.isDefEq.respectTransparency false in
theorem family_chart_ker (i : X ⟶ P) (U : P.affineOpens)
    (V : X.affineOpens) (h : V.1 ≤ i ⁻¹ᵁ U.1) :
    i.ker.ideal U ≤ RingHom.ker (i.appLE U.1 V.1 h).hom := by
  apply (i.ker.cartier473_ker_test U (i.appLE U.1 V.1 h)).mp
  rw [U.2.SpecMap_appLE_fromSpec i V.2 h]
  exact V.2.fromSpec.le_ker_comp i

/-- The ambient equality modulo the defining ideal of the family gives
the required equality on every smaller affine chart of the source. -/
theorem family_chart_power (i : X ⟶ P) (K H : P.IdealSheafData)
    (U : P.affineOpens) (V : X.affineOpens) (h : V.1 ≤ i ⁻¹ᵁ U.1)
    (N : ℕ)
    (eqn : (K.ideal U) ^ (2 * N) ⊔ i.ker.ideal U =
      H.ideal U ⊔ i.ker.ideal U) :
    ((K.comap i).ideal V) ^ (2 * N) = (H.comap i).ideal V := by
  rw [K.cartier473_pull i U V h, H.cartier473_pull i U V h]
  exact chart_power_of_ambient_sup _ _ _ _ _ (family_chart_ker i U V h) eqn

theorem family_chart_power_of_divisor (i : X ⟶ P) (I : X.IdealSheafData)
    (H : P.IdealSheafData) (U : P.affineOpens) (V : X.affineOpens)
    (h : V.1 ≤ i ⁻¹ᵁ U.1) (K : Ideal Γ(P, U.1)) (N : ℕ)
    (divisor : I.ideal V = Ideal.map (i.appLE U.1 V.1 h).hom K)
    (eqn : K ^ (2 * N) ⊔ i.ker.ideal U = H.ideal U ⊔ i.ker.ideal U) :
    (I.ideal V) ^ (2 * N) = (H.comap i).ideal V := by
  rw [divisor, H.cartier473_pull i U V h]
  exact chart_power_of_ambient_sup _ _ _ _ _ (family_chart_ker i U V h) eqn

end Cartier473
