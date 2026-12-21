import OriginalRatio197
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem originalCocycle198 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
      Nonempty E ∧ ∃ u : E → E → Rˣ,
        (∀ b c, (b 1 : R) = (u b c : R) * (c 1 : R)) ∧
        (∀ b c k, u b k = u b c * u c k) ∧ (∀ b, u b b = 1) := by
  intro U H power witness x V hx J R E
  obtain ⟨e,_,_⟩ := originalRatio197 d i f N hN F a power witness x V hx
  choose u hu using fun b c : E => (frameChange164 c b).exists
  refine ⟨⟨e⟩,u,hu,?_,?_⟩
  · intro b c k
    apply (frameChange164 k b).unique (hu b k)
    change (b 1 : R) = ((u b c : R) * (u c k : R)) * (k 1 : R)
    rw [mul_assoc,← hu c k,← hu b c]
  · intro b
    apply (frameChange164 b b).unique (hu b b)
    simp
end Cartier473
