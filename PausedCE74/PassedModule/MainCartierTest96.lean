import MainCartierBasic96
import DivisorAtlas172
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem mainCartierTest96 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {T : Scheme.{0}} (l : T ⟶ X),
    (∀ C ∈ irreducibleComponents X, ∃ z : T, l z ∈ C ∧
      ∃ j, z ∈ l ⁻¹ᵁ X.basicOpen (chart_eval24 i j H)) →
    ∀ (x : X) (V : X.affineOpens) (hx : x ∈ V.1),
      ∃ b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ V.1 x hx).hom (d.ker.ideal V) = Ideal.span {b} ∧
        Function.Injective (fun t : X.presheaf.stalk x => b * t) := by
  intro U H power T l meet
  apply mainCartierBasic96 d i f N hN F a power
  intro C hc
  obtain ⟨z,hz,j,hj⟩ := meet C hc
  exact ⟨l z,hz,j,hj⟩
#print axioms mainCartierTest96
end Cartier473
