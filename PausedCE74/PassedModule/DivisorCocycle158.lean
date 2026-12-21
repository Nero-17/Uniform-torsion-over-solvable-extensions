import ResidueCartier158
import RankUnit
import StalkFamily158
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem divisorCocycle158 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    (∀ C ∈ irreducibleComponents X, ∃ x ∈ C, ∃ j, ∃ hx : x ∈ (U j).1,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
        ((X.presheaf.germ (U j).1 x hx).hom (chart_eval24 i j H)) ≠ 0) →
    ∀ (x : X) (V : X.affineOpens) (hx : x ∈ V.1),
      let T := {j // x ∈ (U j).1}
      let J := Ideal.map (X.presheaf.germ V.1 x hx).hom (d.ker.ideal V)
      ∃ g : T → X.presheaf.stalk x,
        (∀ j, J = Ideal.span ({g j} : Set (X.presheaf.stalk x))) ∧
        (∀ j, Function.Injective (fun t : X.presheaf.stalk x => g j * t)) ∧
        ∃! u : T → T → (X.presheaf.stalk x)ˣ,
          (∀ j k, g j = (u j k : X.presheaf.stalk x) * g k) ∧
          (∀ j k l, u j l = u j k * u k l) ∧
          (∀ j, u j j = 1) ∧ (∀ j k, u k j = (u j k)⁻¹) := by
  intro U H power witness x V hx T J
  have localGen (j : T) : ∃ b : X.presheaf.stalk x, J = Ideal.span {b} ∧
      Function.Injective (fun t : X.presheaf.stalk x => b * t) := by
    obtain ⟨b,hb,reg⟩ := residueCartier158 d i f N hN F a power witness x (U j.val) j.property
    exact ⟨b,(d.ker.cartier473_germ_eq (U := V) (V := U j.val) hx j.property).trans hb,reg⟩
  choose g gen reg using localGen
  exact ⟨g,gen,reg,stalkFamily158 J g gen reg⟩
end Cartier473
