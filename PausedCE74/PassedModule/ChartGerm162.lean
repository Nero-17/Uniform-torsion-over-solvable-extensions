import StandardRefinement142
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem chartGerm162 {X S : Scheme.{0}} [IsAffine S] {ι : Type}
    (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion i] (j : ι)
    (W : X.Opens) (h : W ≤ (cover06 i (standard_open09 S j)).1)
    (x : X) (hx : x ∈ W) (H : MvPolynomial ι Γ(S,⊤)) :
    (X.presheaf.germ W x hx).hom (chart_restrict26 i j W h H) =
      (X.presheaf.germ (cover06 i (standard_open09 S j)).1 x (h hx)).hom (chart_eval24 i j H) := by
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (X.presheaf.germ_res (homOfLE h) x hx)) (chart_eval24 i j H)

set_option backward.isDefEq.respectTransparency false in
theorem chartGermUnit162 {X S : Scheme.{0}} [IsAffine S] {ι : Type}
    (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion i] (j k : ι)
    (W : X.Opens) (hj : W ≤ (cover06 i (standard_open09 S j)).1)
    (hk : W ≤ (cover06 i (standard_open09 S k)).1)
    (x : X) (hx : x ∈ W) (H : MvPolynomial ι Γ(S,⊤))
    (v : Γ(X,W)ˣ)
    (hv : chart_restrict26 i j W hj H = (v : Γ(X,W)) * chart_restrict26 i k W hk H) :
    (X.presheaf.germ (cover06 i (standard_open09 S j)).1 x (hj hx)).hom (chart_eval24 i j H) =
      (Units.map (X.presheaf.germ W x hx).hom.toMonoidHom v : X.presheaf.stalk x) *
      (X.presheaf.germ (cover06 i (standard_open09 S k)).1 x (hk hx)).hom (chart_eval24 i k H) := by
  rw [← chartGerm162 i j W hj x hx H, ← chartGerm162 i k W hk x hx H, hv, map_mul]
  rfl
end Cartier473
