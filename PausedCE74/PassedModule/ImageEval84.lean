import ImageNat76
import JoinStandard26

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
namespace Cartier473
variable {S X : Scheme.{0}} [IsAffine S] {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)

theorem imageEval84 (i : X ⟶ P) [QuasiCompact i] (j : Fin m)
    (V : (P).affineOpens) (h : V ≤ standard_open09 S j)
    (J : Ideal (MvPolynomial {r : Fin m // r ≠ j} Γ(S, ⊤)))
    (eqJ : Ideal.map (ambientEval26 (S := S) j) J =
      i.ker.ideal (standard_open09 S j)) :
    Ideal.map (((P).presheaf.map
      (homOfLE (show V.1 ≤ (standard_open09 S j).1 from h)).op).hom.comp
        (ambientEval26 (S := S) j)) J = i.ker.ideal V :=
  imageNat76 i (U := standard_open09 S j) (V := V) h
    (ambientEval26 (S := S) j) J eqJ

end Cartier473
