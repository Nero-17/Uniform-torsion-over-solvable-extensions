import MainDivisorSingle95
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem divisorCommon95 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {P Q T R : Scheme.{0}} (l : T ⟶ X) (p : P ⟶ T) (q : Q ⟶ T)
      (u : R ⟶ P) (v : R ⟶ Q), u ≫ p = v ≫ q →
      ∀ A : B.Opens,
        ((u ≫ p ≫ l) ⁻¹' (d.ker.support : Set X))ᶜ ∩
          (((u ≫ p ≫ l) ⁻¹ᵁ (f ⁻¹ᵁ A)) : Set R) =
        ⋃ j : ι, (((v ≫ q ≫ l) ⁻¹ᵁ X.basicOpen (chart_eval24 i j H) ⊓
          ((v ≫ q ≫ l) ≫ f) ⁻¹ᵁ A : R.Opens) : Set R) := by
  intro U H power P Q T R l p q u v same A
  have eq : u ≫ p ≫ l = v ≫ q ≫ l := by rw [← Category.assoc,same,Category.assoc]
  rw [eq]
  exact divisorSingle95 d i f N hN F a power (v ≫ q ≫ l) A
#print axioms divisorCommon95
end Cartier473
