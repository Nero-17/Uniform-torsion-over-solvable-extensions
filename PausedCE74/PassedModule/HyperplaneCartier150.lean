import RealGerms
import Cartier473Join
import StandardRefinement142
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem hyperplaneCartier150 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    (∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((d.ker ^ (2*N)).support : Set X)) →
    ∀ (x : X) (V : X.affineOpens) (hx : x ∈ V.1),
      ∃ b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ V.1 x hx).hom (d.ker.ideal V) = Ideal.span {b} ∧
        Function.Injective (fun t : X.presheaf.stalk x => b * t) := by
  intro U H power avoid x V hx
  have cover : ∀ y : X, ∃ j, y ∈ (U j).1 := by
    intro y
    obtain ⟨j,hj⟩ := standard_cover09 S (i y)
    exact ⟨j,hj⟩
  obtain ⟨j,hj,he,hinj⟩ := family_germs_regular_hyperplane f d.ker
    (d.ker ^ (2*N)) U cover N (fun j => chart_eval24 i j H)
    (fun _ => rfl) power avoid x V hx
  exact HilbertGroup.cartier_of_power_local _ (2*N) (by omega)
    ((X.presheaf.germ (U j).1 x hj).hom (chart_eval24 i j H)) hinj he
end Cartier473
