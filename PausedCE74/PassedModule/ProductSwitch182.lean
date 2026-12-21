import AppSwitch182
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem productSwitch182 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {Y : Scheme.{0}} (q : Y ⟶ B) {κ : Type} (V : κ → Y.Opens),
      let g := pullback.fst f q
      let W := fun b : ι × κ => g ⁻¹ᵁ (U b.1).1 ⊓ pullback.snd f q ⁻¹ᵁ V b.2
      let s := fun b : ι × κ => (g.appLE (U b.1).1 (W b) inf_le_left).hom (chart_eval24 i b.1 H)
      ∀ b c : ι × κ,
        (pullback f q).basicOpen (((pullback f q).presheaf.map
          (homOfLE (show W b ⊓ W c ≤ W b from inf_le_left)).op).hom (s b)) =
        (pullback f q).basicOpen (((pullback f q).presheaf.map
          (homOfLE (show W b ⊓ W c ≤ W c from inf_le_right)).op).hom (s c)) := by
  intro U H power Y q κ V g W s b c
  exact appSwitch182 d i f N hN F a power g b.1 c.1 (W b) (W c) (W b ⊓ W c)
    inf_le_left inf_le_left inf_le_left inf_le_right
end Cartier473
