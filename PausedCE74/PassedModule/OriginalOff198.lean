import OriginalRatio197
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem originalOff198 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
      x ∉ d.ker.support → ∀ b : E, ∀ z : R, ∃! t : R, (b 1 : R) * t = z := by
  intro U H power witness x V hx J R E
  intro off b z
  obtain ⟨e,h,he⟩ := originalRatio197 d i f N hN F a power witness x V hx
  obtain ⟨v,hv,_⟩ := he b
  have unit : IsUnit (b 1 : R) := by
    rw [hv 1]
    exact v.isUnit.mul (h.mp off)
  obtain ⟨w,hw⟩ := unit.exists_right_inv
  have eq : (b 1 : R) * (w*z) = z := by rw [← mul_assoc, hw, one_mul]
  exact ⟨w*z,eq,fun t ht => unit.mul_left_cancel (ht.trans eq.symm)⟩
end Cartier473
