import OriginalCocycle198
import AnyFrame164
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem originalPower198 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
      let J := Ideal.map (X.presheaf.germ V.1 x hx).hom (d.ker.ideal V)
      let R := X.presheaf.stalk x
      let E := R ≃ₗ[R] J
      ∃ e : E, ∃ v : E → Rˣ, ∀ j, ∀ hj : x ∈ (U j).1, ∃ u : Rˣ,
        ∀ b : E, (b 1 : R) ^ (2*N) = (↑(v b ^ (2*N) * u) : R) *
          (X.presheaf.germ (U j).1 x hj).hom (chart_eval24 i j H) := by
  intro U H power witness x V hx J R E
  obtain ⟨e,_,he⟩ := originalFrame197 d i f N hN F a power witness x V hx
  obtain ⟨_,u,hu,_,_⟩ := originalCocycle198 d i f N hN F a power witness x V hx
  refine ⟨e,fun b => u b e,?_⟩
  intro j hj
  obtain ⟨v,hv,_⟩ := he j hj
  exact ⟨v,fun b => framePower168 (u b e) v (2*N) (hu b e) hv⟩
end Cartier473
