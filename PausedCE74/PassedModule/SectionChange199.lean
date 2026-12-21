import SectionCoordinate199
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem sectionChange199 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
      ∀ (z : Γ(X,V.1)), z ∈ d.ker.ideal V →
        ∃! c : E → R, (∀ e, (X.presheaf.germ V.1 x hx).hom z = c e * (e 1 : R)) ∧
          ∀ (e b : E) (u : Rˣ), (b 1 : R) = (u : R) * (e 1 : R) →
            c e = c b * (u : R) := by
  intro U H power witness x V hx J R E
  intro z hz
  have h := (sectionCoordinate199 d i f N hN F a power witness x V hx).2
  choose c hc using fun e : E => (h e z hz).exists
  refine ⟨c,⟨hc,?_⟩,?_⟩
  · intro e b u hu
    apply (h e z hz).unique (hc e)
    exact (hc b).trans ((congrArg (fun y : R => c b * y) hu).trans (mul_assoc _ _ _).symm)
  · intro w hw
    funext e
    exact (h e z hz).unique (hw.1 e) (hc e)
end Cartier473
