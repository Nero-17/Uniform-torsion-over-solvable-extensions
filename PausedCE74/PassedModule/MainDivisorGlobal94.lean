import DivisorAtlas172
import MainDivisorRestricted93
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem divisorGlobal94 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {Y : Scheme.{0}} (q : Y ⟶ B) {κ : Type} (V : κ → Y.Opens),
      (∀ y : Y, ∃ k, y ∈ V k) →
      ∀ {T : Scheme.{0}} (l : T ⟶ X) (r : T ⟶ Y), l ≫ f = r ≫ q →
      ∀ A : B.Opens, (l ⁻¹' (d.ker.support : Set X))ᶜ ∩
        ((l ⁻¹ᵁ (f ⁻¹ᵁ A)) : Set T) =
        ⋃ b : ι × κ, ((l ⁻¹ᵁ X.basicOpen (chart_eval24 i b.1 H) ⊓
          r ⁻¹ᵁ (V b.2 ⊓ q ⁻¹ᵁ A) : T.Opens) : Set T) := by
  intro U H power Y q κ V hv T l r same A
  let h := pullback.lift l r same
  have hl : h ≫ pullback.fst f q = l := pullback.lift_fst _ _ _
  have hr : h ≫ pullback.snd f q = r := pullback.lift_snd _ _ _
  have eq := congrArg (fun Z : Set ↥(pullback f q : Scheme.{0}) => h ⁻¹' Z)
    (divisorRestricted93 d i f N hN F a power q V hv A)
  dsimp only at eq
  rw [Set.preimage_iUnion] at eq
  change ((h ≫ pullback.fst f q) ⁻¹' (d.ker.support : Set X))ᶜ ∩
    (((h ≫ pullback.fst f q) ⁻¹ᵁ (f ⁻¹ᵁ A)) : Set T) =
    ⋃ b : ι × κ, (((h ≫ pullback.fst f q) ⁻¹ᵁ X.basicOpen (chart_eval24 i b.1 H) ⊓
      (h ≫ pullback.snd f q) ⁻¹ᵁ (V b.2 ⊓ q ⁻¹ᵁ A) : T.Opens) : Set T) at eq
  rw [hl,hr] at eq
  exact eq

#print axioms divisorGlobal94
end Cartier473
