import Fiber25
open AlgebraicGeometry CategoryTheory
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem fiber_images26 {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i] {ι : Type} (V : ι → P.affineOpens)
    {R : ι → Type} [∀ j, CommRing (R j)] (q : ∀ j, R j →+* Γ(P,(V j).1))
    (K J : ∀ j, Ideal (R j))
    (eK : ∀ j, (Γ(P,(V j).1) ⧸ Ideal.map (q j) (K j)) ≃+*
      Γ(D,(d ≫ i) ⁻¹ᵁ (V j).1))
    (eJ : ∀ j, (Γ(P,(V j).1) ⧸ Ideal.map (q j) (J j)) ≃+*
      Γ(X,i ⁻¹ᵁ (V j).1))
    (hK : ∀ j x, eK j (Ideal.Quotient.mk (Ideal.map (q j) (K j)) x) = (d ≫ i).app (V j).1 x)
    (hJ : ∀ j x, eJ j (Ideal.Quotient.mk (Ideal.map (q j) (J j)) x) = i.app (V j).1 x) :
    (∀ j, Ideal.map (q j) (K j) = (d ≫ i).ker.ideal (V j)) ∧
    (∀ j, Ideal.map (q j) (J j) = i.ker.ideal (V j)) :=
  ⟨fun j => fiber_image25 (d ≫ i) (V j) (q j) (K j) (eK j) (hK j),
   fun j => fiber_image25 i (V j) (q j) (J j) (eJ j) (hJ j)⟩

end Cartier473
