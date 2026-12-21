import ChartAvoid150
import Transition150
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem divisorRestriction158 {X S : Scheme.{0}} [IsAffine S] {ι : Type}
    (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion i]
    (j k : ι) (H : MvPolynomial ι Γ(S,⊤))
    (W T : X.affineOpens) (hj : W ≤ cover06 i (standard_open09 S j))
    (hk : W ≤ cover06 i (standard_open09 S k)) (ht : T ≤ W)
    [IsReduced Γ(X,T.1)]
    (avoid : ∀ P ∈ minimalPrimes Γ(X,T.1),
      chart_restrict26 i k T.1 (ht.trans hk) H ∉ P)
    (u : Γ(X,W.1)ˣ) (v : Γ(X,T.1)ˣ)
    (hu : chart_restrict26 i j W.1 hj H = (u : Γ(X,W.1)) * chart_restrict26 i k W.1 hk H)
    (hv : chart_restrict26 i j T.1 (ht.trans hj) H =
      (v : Γ(X,T.1)) * chart_restrict26 i k T.1 (ht.trans hk) H) :
    v = Units.map (X.presheaf.map (homOfLE (show T.1 ≤ W.1 from ht)).op).hom.toMonoidHom u := by
  apply transitionRestrict150 _ _ _ u v hu
  · rw [chartRefine113, chartRefine113]
    exact hv
  · rw [chartRefine113]
    exact chart_mul_injective_of_avoids_minimalPrimes _ avoid

set_option backward.isDefEq.respectTransparency false in
theorem divisorTriple158 {X S : Scheme.{0}} [IsAffine S] {ι : Type}
    (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion i]
    (j k l : ι) (H : MvPolynomial ι Γ(S,⊤))
    (W : X.affineOpens) (hj : W ≤ cover06 i (standard_open09 S j))
    (hk : W ≤ cover06 i (standard_open09 S k)) (hl : W ≤ cover06 i (standard_open09 S l))
    [IsReduced Γ(X,W.1)]
    (avoid : ∀ P ∈ minimalPrimes Γ(X,W.1), chart_restrict26 i l W.1 hl H ∉ P)
    (u v w : Γ(X,W.1)ˣ)
    (hu : chart_restrict26 i j W.1 hj H = (u : Γ(X,W.1)) * chart_restrict26 i k W.1 hk H)
    (hv : chart_restrict26 i k W.1 hk H = (v : Γ(X,W.1)) * chart_restrict26 i l W.1 hl H)
    (hw : chart_restrict26 i j W.1 hj H = (w : Γ(X,W.1)) * chart_restrict26 i l W.1 hl H) :
    w = u * v :=
  transitionCocycle150 (chart_mul_injective_of_avoids_minimalPrimes _ avoid) hu hv hw
end Cartier473
