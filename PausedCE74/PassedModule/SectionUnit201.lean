import SectionChart201
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem sectionUnit201 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
          let T := {j // x ∈ (U j).1}
          let Q := fun j : T => (X.presheaf.germ (U j.val).1 x j.property).hom (chart_eval24 i j.val H)
          ∀ e : E, ∃ c : R, ∃ u : T → Rˣ,
            (∀ j, (X.presheaf.germ A x (ha hw)).hom (y ^ (2*N)) =
              (c ^ (2*N) * (u j : R)) * Q j) ∧
            ∀ j k, c ^ (2*N) * (u k : R) =
              (c ^ (2*N) * (u j : R)) * (↑((u j)⁻¹ * u k) : R) := by
  intro U H power witness x V hx J R E
  intro z hz A W ha hv hw y h T Q e
  obtain ⟨c,u,he,_⟩ := sectionChart201 d i f N hN F a power witness x V hx z hz A W ha hv hw y h e
  refine ⟨c,u,he,?_⟩
  intro j k
  have hv : (u j : R) * (↑((u j)⁻¹ * u k) : R) = (u k : R) :=
    congrArg (fun v : Rˣ => (v : R)) (mul_inv_cancel_left (u j) (u k))
  rw [mul_assoc,hv]
end Cartier473
