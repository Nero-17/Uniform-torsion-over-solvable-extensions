import ExtPower90

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
open scoped Pointwise
namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem restrictedImage94 [IsAffine S] {Y X : Scheme.{0}} (d : Y ⟶ X) (i : X ⟶ P)
    (j : Fin m) [DecidableEq (MvPolynomial (Fin m) Γ(S, ⊤))]
    (g : Finset (MvPolynomial (Fin m) Γ(S, ⊤)))
    (deg : MvPolynomial (Fin m) Γ(S, ⊤) → ℕ) (D N : ℕ)
    (K : Ideal (MvPolynomial (Fin m) Γ(S, ⊤)))
    (gen : Ideal.span (↑g : Set (MvPolynomial (Fin m) Γ(S, ⊤))) = K)
    (eqK : Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) K) =
      (d ≫ i).ker.ideal (standard_open09 S j))
    (I : Ideal Γ(X, i ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j)))
    (eqD : I = Ideal.map (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      ((d ≫ i).ker.ideal (standard_open09 S j))) :
    Ideal.span ((fun p => (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom
      (ambientEval26 (S := S) j (dehom11 Γ(S, ⊤) j
        (p * MvPolynomial.X j ^ (D - deg p))))) ''
          (↑(g ^ (2 * N)) : Set (MvPolynomial (Fin m) Γ(S, ⊤)))) = I ^ (2 * N) := by
  rw [restrictedPower90 i j g deg D N, gen, eqK, eqD]

end
end Cartier473
