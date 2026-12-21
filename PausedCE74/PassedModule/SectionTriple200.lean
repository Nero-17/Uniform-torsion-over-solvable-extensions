import SectionRatio200
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem sectionTriple200 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
        ∀ (A W : X.Opens) (ha : W ≤ A) (hv : W ≤ V.1) (hw : x ∈ W) (y : Γ(X,A)),
          (X.presheaf.map (homOfLE hv).op).hom z =
            (X.presheaf.map (homOfLE ha).op).hom y →
          ∀ e b k : E, ∃ u v : Rˣ,
            (b 1 : R) = (u : R) * (e 1 : R) ∧ (k 1 : R) = (v : R) * (b 1 : R) ∧
            ∀ t : R, (X.presheaf.germ A x (ha hw)).hom y = t * (k 1 : R) →
              (X.presheaf.germ V.1 x hx).hom z = (t * (v : R) * (u : R)) * (e 1 : R) := by
  intro U H power witness x V hx J R E
  intro z hz A W ha hv hw y h e b k
  obtain ⟨u,⟨hu,transfer⟩,_⟩ := sectionRatio200 d i f N hN F a power witness x V hx z hz A W ha hv hw y h e b
  obtain ⟨v,hv',_⟩ := frameChange164 b k
  refine ⟨u,v,hu,hv',?_⟩
  intro t ht
  apply transfer (t * (v : R))
  exact ht.trans ((congrArg (fun r : R => t * r) hv').trans (mul_assoc _ _ _).symm)
end Cartier473
