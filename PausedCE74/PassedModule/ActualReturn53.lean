import JoinStandard26
import ReturnChart51

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload MvPolynomial
namespace Cartier473
variable {S X : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem actual_return53 (i : X ⟶ P) (j : Fin m)
    (surj : Function.Surjective (ambientEval26 (S := S) j))
    (J : Ideal (MvPolynomial (Fin m) Γ(S, ⊤)))
    (F : Set (MvPolynomial (Fin m) Γ(S, ⊤))) (gen : Ideal.span F = J)
    (vanish : ∀ p ∈ F, (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (ambientEval26 (S := S) j (dehom11 Γ(S, ⊤) j p)) = 0)
    (u : Γ(X, i ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)) →+*
      (MvPolynomial {k : Fin m // k ≠ j} Γ(S, ⊤) ⧸ Ideal.map (dehom11 Γ(S, ⊤) j) J))
    (hc : ∀ c, u ((i.app (π₂ ⁻¹ᵁ coordOpen j)).hom (ambientCoeff26 (S := S) j c)) =
      Ideal.Quotient.mk (Ideal.map (dehom11 Γ(S, ⊤) j) J) (C c))
    (hx : ∀ k : {k : Fin m // k ≠ j},
      u ((i.app (π₂ ⁻¹ᵁ coordOpen j)).hom (linear07_coord S j k.val)) =
      Ideal.Quotient.mk (Ideal.map (dehom11 Γ(S, ⊤) j) J) (MvPolynomial.X k)) :
    Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) J) =
      RingHom.ker (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom := by
  refine chart_return51 (ambientEval26 (S := S) j) (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
    surj _ ((dehom11 Γ(S, ⊤) j) '' F) ?_ ?_ u ?_ ?_
  · rw [← Ideal.map_span, gen]
  · rintro _ ⟨p, hp, rfl⟩
    exact vanish p hp
  · intro c
    simpa only [ambientEval26, MvPolynomial.eval₂Hom_C] using hc c
  · intro k
    have hX : ambientEval26 (S := S) j (MvPolynomial.X k) = linear07_coord S j k.val := by
      unfold ambientEval26
      change MvPolynomial.eval₂ (ambientCoeff26 (S := S) j)
        (fun k : {k : Fin m // k ≠ j} => linear07_coord S j k.val)
        (MvPolynomial.X k) = _
      rw [MvPolynomial.eval₂_X]
    rw [hX]
    exact hx k

end Cartier473
