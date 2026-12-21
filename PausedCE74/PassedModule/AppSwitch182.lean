import AppChart182
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem appSwitch182 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {Y : Scheme.{0}} (g : Y ⟶ X) (j k : ι) (V W T : Y.Opens)
      (hj : V ≤ g ⁻¹ᵁ (U j).1) (hk : W ≤ g ⁻¹ᵁ (U k).1) (aV : T ≤ V) (aW : T ≤ W),
      Y.basicOpen ((Y.presheaf.map (homOfLE aV).op).hom
        ((g.appLE (U j).1 V hj).hom (chart_eval24 i j H))) =
      Y.basicOpen ((Y.presheaf.map (homOfLE aW).op).hom
        ((g.appLE (U k).1 W hk).hom (chart_eval24 i k H))) := by
  intro U H power Y g j k V W T hj hk aV aW
  rw [appRefine182, appRefine182]
  apply SetLike.coe_injective
  exact (appChart182 d i f N hN F a power g j T (aV.trans hj)).trans
    (appChart182 d i f N hN F a power g k T (aW.trans hk)).symm
end Cartier473
