import ReturnStandard80
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload MvPolynomial
namespace Cartier473
variable {S X : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem return_evaluate87 (i : X ⟶ P) [IsClosedImmersion i] (j : Fin m)
    (aff : IsAffineOpen (π₂ ⁻¹ᵁ coordOpen j))
    {Z : CommRingCat.{0}} (f : Z ⟶ Γ(S, ⊤)) (g : Z ⟶ Γ(projective (Fin m), coordOpen j))
    (pull : IsPullback (Spec.map (CommRingCat.ofHom (ambientCoeff26 (S := S) j)))
      (Spec.map ((π₂).app (coordOpen j))) (Spec.map f) (Spec.map g))
    (generate : Algebra.adjoin ℤ (Set.range (fun k : Fin m => coordRatio k j)) = ⊤)
    (J : Ideal (MvPolynomial {k : Fin m // k ≠ j} Γ(S, ⊤)))
    (u : Γ(X, i ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) →+*
      (MvPolynomial {k : Fin m // k ≠ j} Γ(S, ⊤) ⧸ J))
    (V : X.Opens) (inc : V ≤ i ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j))
    (hc : ∀ c : Γ(S, ⊤), u (i.app (π₂ ⁻¹ᵁ coordOpen j)
      (ambientEval26 (S := S) j (C c))) = Ideal.Quotient.mk J (C c))
    (hx : ∀ t : {k : Fin m // k ≠ j}, u (i.app (π₂ ⁻¹ᵁ coordOpen j)
      (ambientEval26 (S := S) j (MvPolynomial.X t))) = Ideal.Quotient.mk J (MvPolynomial.X t))
    (pivot : {k : Fin m // k ≠ j})
    [Algebra Γ(X, i ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) Γ(X,V)]
    [IsLocalization.Away
      ((i.app (π₂ ⁻¹ᵁ coordOpen j)).hom (ambientEval26 (S := S) j (MvPolynomial.X pivot))) Γ(X,V)]
    (restrict : algebraMap Γ(X, i ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) Γ(X,V) =
      (X.presheaf.map (homOfLE inc).op).hom) :
    ∃ v : Γ(X,V) →+* Localization.Away (Ideal.Quotient.mk J (MvPolynomial.X pivot)),
      (algebraMap (MvPolynomial {k : Fin m // k ≠ j} Γ(S, ⊤) ⧸ J)
        (Localization.Away (Ideal.Quotient.mk J (MvPolynomial.X pivot)))).comp u =
        v.comp (X.presheaf.map (homOfLE inc).op).hom ∧
      ∀ a, v (X.presheaf.map (homOfLE inc).op
        (i.app (π₂ ⁻¹ᵁ coordOpen j) (ambientEval26 (S := S) j a))) =
        algebraMap (MvPolynomial {k : Fin m // k ≠ j} Γ(S, ⊤) ⧸ J)
          (Localization.Away (Ideal.Quotient.mk J (MvPolynomial.X pivot)))
          (Ideal.Quotient.mk J a) := by
  have sq : Function.Surjective ((i.app (π₂ ⁻¹ᵁ coordOpen j)).hom.comp
      (ambientEval26 (S := S) j)) :=
    (i.app_surjective _ aff).comp (ambient_spec67 j f g pull generate)
  obtain ⟨v, hv, heval⟩ := return_open77
    (B := Localization.Away (Ideal.Quotient.mk J (MvPolynomial.X pivot)))
    inc J ((i.app (π₂ ⁻¹ᵁ coordOpen j)).hom.comp (ambientEval26 (S := S) j))
    sq u hc hx pivot restrict
  exact ⟨v, hv, heval⟩

end Cartier473

