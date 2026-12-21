import SectionKernel53
import KernelFiltration46

open AlgebraicGeometry CategoryTheory
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem return_sections55 {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i] (U : P.affineOpens)
    {R : Type*} [CommRing R] (q : R →+* Γ(P,U.1)) (sq : Function.Surjective q)
    (J K : Ideal R) (F G : Set R) (hF : Ideal.span F = J) (hG : Ideal.span G = K)
    (zJ : ∀ a ∈ F, i.app U.1 (q a) = 0)
    (zK : ∀ a ∈ G, (d ≫ i).app U.1 (q a) = 0)
    (u : Γ(X,i ⁻¹ᵁ U.1) →+* (R ⧸ J))
    (v : Γ(D,(d ≫ i) ⁻¹ᵁ U.1) →+* (R ⧸ K))
    (hu : ∀ a, u (i.app U.1 (q a)) = Ideal.Quotient.mk J a)
    (hv : ∀ a, v ((d ≫ i).app U.1 (q a)) = Ideal.Quotient.mk K a) :
    Ideal.map q J = i.ker.ideal U ∧
    Ideal.map q K = (d ≫ i).ker.ideal U ∧
    Ideal.map (i.app U.1).hom (Ideal.map q K) =
      RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom ∧
    ∀ n : ℕ, Ideal.map (i.app U.1).hom (Ideal.map q (K ^ n ⊔ J)) =
      (RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom) ^ n := by
  exact section_kernel53 d i U q sq J K
    (kernel_of_chart_lift46 ((i.app U.1).hom.comp q) J F hF zJ u hu)
    (kernel_of_chart_lift46 (((d ≫ i).app U.1).hom.comp q) K G hG zK v hv)

end Cartier473
