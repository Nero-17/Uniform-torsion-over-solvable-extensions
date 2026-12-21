import DivisorAtlas172
import MainBaseRectangles984
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem divisorRestricted93 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {Y : Scheme.{0}} (q : Y ⟶ B) {κ : Type} (V : κ → Y.Opens),
      (∀ y : Y, ∃ k, y ∈ V k) →
      ∀ A : B.Opens, ((pullback.fst f q) ⁻¹' (d.ker.support : Set X))ᶜ ∩
        ((pullback.fst f q ⁻¹ᵁ (f ⁻¹ᵁ A)) : Set ↥(pullback f q : Scheme.{0})) =
        ⋃ b : ι × κ, ((pullback.fst f q ⁻¹ᵁ X.basicOpen (chart_eval24 i b.1 H) ⊓
          pullback.snd f q ⁻¹ᵁ (V b.2 ⊓ q ⁻¹ᵁ A) : (pullback f q).Opens) : Set ↥(pullback f q : Scheme.{0})) := by
  intro U H power Y q κ V hv A
  exact baseRestrictedCover984 f q (d.ker.support : Set X)
    (fun j => X.basicOpen (chart_eval24 i j H)) V
    (divisorAtlas172 d i f N hN F a power).1 hv A
#print axioms divisorRestricted93
end Cartier473

