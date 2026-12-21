import PrincipalReturn94
import LocalReturn99
open AlgebraicGeometry CategoryTheory
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem chart_return99 {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i] (U : P.affineOpens)
    {R : Type*} [CommRing R] (q : R →+* Γ(P,U.1)) (sq : Function.Surjective q)
    (J K : Ideal R) (t : R) (defK : K = Ideal.span ({t} : Set R) ⊔ J)
    (aff : IsAffineOpen (i ⁻¹ᵁ U.1))
    (e : (R ⧸ J) ≃+* Γ(X,i ⁻¹ᵁ U.1))
    (comm : ∀ a, e (Ideal.Quotient.mk J a) = i.app U.1 (q a))
    (l : (Γ(X,i ⁻¹ᵁ U.1) ⧸ Ideal.span ({i.app U.1 (q t)} : Set Γ(X,i ⁻¹ᵁ U.1))) →+*
      Γ(D,d ⁻¹ᵁ (i ⁻¹ᵁ U.1)))
    (inj : Function.Injective l)
    (hl : ∀ b, l (Ideal.Quotient.mk (Ideal.span ({i.app U.1 (q t)} :
      Set Γ(X,i ⁻¹ᵁ U.1))) b) = d.app (i ⁻¹ᵁ U.1) b) :
    Ideal.map q K = (d ≫ i).ker.ideal U ∧
    Ideal.map q J = i.ker.ideal U ∧
    ∃ v : Γ(D,(d ≫ i) ⁻¹ᵁ U.1) →+* (R ⧸ K),
      ∀ a, v ((d ≫ i).app U.1 (q a)) = Ideal.Quotient.mk K a := by
  obtain ⟨zJ, hu⟩ := first_return99 i U.1 q J e comm
  exact principal_return94 d i U q sq J K t defK zJ e.symm.toRingHom hu aff
    (divisor_kernel99 d (i ⁻¹ᵁ U.1) (i.app U.1 (q t)) l inj hl)

end Cartier473
