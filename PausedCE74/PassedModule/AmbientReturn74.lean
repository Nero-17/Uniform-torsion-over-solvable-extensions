import SpecReflect67
import ReturnChart51

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload MvPolynomial
namespace Cartier473
variable {S X : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem ambient_return74 (i : X ⟶ P) (j : Fin m)
    {Z : CommRingCat.{0}} (f : Z ⟶ Γ(S, ⊤)) (g : Z ⟶ Γ(projective (Fin m), coordOpen j))
    (pull : IsPullback (Spec.map (CommRingCat.ofHom (ambientCoeff26 (S := S) j)))
      (Spec.map ((π₂).app (coordOpen j))) (Spec.map f) (Spec.map g))
    (generate : Algebra.adjoin ℤ (Set.range (fun k : Fin m => coordRatio k j)) = ⊤)
    (J : Ideal (MvPolynomial {k : Fin m // k ≠ j} Γ(S, ⊤)))
    (F : Set (MvPolynomial {k : Fin m // k ≠ j} Γ(S, ⊤))) (gen : Ideal.span F = J)
    (vanish : ∀ a ∈ F, (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (ambientEval26 (S := S) j a) = 0)
    (u : Γ(X, i ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) →+*
      (MvPolynomial {k : Fin m // k ≠ j} Γ(S, ⊤) ⧸ J))
    (hc : ∀ r : Γ(S, ⊤), u ((i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (ambientEval26 (S := S) j (C r))) = Ideal.Quotient.mk J (C r))
    (hx : ∀ k : {k : Fin m // k ≠ j}, u ((i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (ambientEval26 (S := S) j (MvPolynomial.X k))) =
        Ideal.Quotient.mk J (MvPolynomial.X k)) :
    Ideal.map (ambientEval26 (S := S) j) J =
      RingHom.ker (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom :=
  chart_return51 (ambientEval26 (S := S) j) (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
    (ambient_spec67 j f g pull generate) J F gen vanish u hc hx

end Cartier473
