import ChartUnit146
import ChartReduced
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem chartAvoid150 {X D S : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion i]
    (N : ℕ) (j k : ι) (H : MvPolynomial ι Γ(S,⊤))
    (W : X.affineOpens) (hj : W ≤ cover06 i (standard_open09 S j))
    (hk : W ≤ cover06 i (standard_open09 S k))
    (eq : ∀ l, (d.ker.ideal (cover06 i (standard_open09 S l))) ^ (2*N) =
      Ideal.span ({chart_eval24 i l H} : Set _))
    [IsReduced Γ(X,W.1)]
    (avoid : ∀ P ∈ minimalPrimes Γ(X,W.1), chart_restrict26 i j W.1 hj H ∉ P) :
    ∃! u : Γ(X,W.1)ˣ, chart_restrict26 i j W.1 hj H =
      (u : Γ(X,W.1)) * chart_restrict26 i k W.1 hk H :=
  chartUnit146 d i N j k H W hj hk eq
    (chart_mul_injective_of_avoids_minimalPrimes _ avoid)
end Cartier473
