import Image06
import ChartRefine113
import ChartUnit115
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
variable {D X S : Scheme.{0}} [IsAffine S] {I : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective I)
    [IsClosedImmersion d] [IsClosedImmersion i]

theorem standardPower115 (j : I) (U : X.affineOpens)
    (h : U.1 ≤ i ⁻¹ᵁ (standard_open09 S j).1) (n : ℕ) :
    Ideal.map (i.appLE (standard_open09 S j).1 U.1 h).hom
      (((d ≫ i).ker.ideal (standard_open09 S j)) ^ n) = (d.ker.ideal U) ^ n := by
  rw [Ideal.map_pow, ← closedImage06 d i (standard_open09 S j) U h]

theorem standardOverlap115 (j k : I) (U : X.affineOpens)
    (hj : U.1 ≤ i ⁻¹ᵁ (standard_open09 S j).1)
    (hk : U.1 ≤ i ⁻¹ᵁ (standard_open09 S k).1) (n : ℕ) :
    Ideal.map (i.appLE (standard_open09 S j).1 U.1 hj).hom
      (((d ≫ i).ker.ideal (standard_open09 S j)) ^ n) =
    Ideal.map (i.appLE (standard_open09 S k).1 U.1 hk).hom
      (((d ≫ i).ker.ideal (standard_open09 S k)) ^ n) :=
  (standardPower115 d i j U hj n).trans (standardPower115 d i k U hk n).symm

theorem standardTransition115 (j k : I) (U : X.affineOpens)
    (hj : U.1 ≤ i ⁻¹ᵁ (standard_open09 S j).1)
    (hk : U.1 ≤ i ⁻¹ᵁ (standard_open09 S k).1) (N : ℕ)
    (a b : Γ(X, U.1)) (ha : Function.Injective (fun z : Γ(X,U.1) => a * z))
    (ej : Ideal.map (i.appLE (standard_open09 S j).1 U.1 hj).hom
      (((d ≫ i).ker.ideal (standard_open09 S j)) ^ (2 * N)) = Ideal.span {a})
    (ek : Ideal.map (i.appLE (standard_open09 S k).1 U.1 hk).hom
      (((d ≫ i).ker.ideal (standard_open09 S k)) ^ (2 * N)) = Ideal.span {b}) :
    ∃! u : Γ(X,U.1)ˣ, b = a * (u : Γ(X,U.1)) :=
  chartUnit115 a b ha (ej.symm.trans ((standardOverlap115 d i j k U hj hk (2 * N)).trans ek))
end Cartier473
