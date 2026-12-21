import DivisorAtlas172
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem chartPull178 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {Y : Scheme.{0}} (g : Y ⟶ X) (j : ι),
      (g ⁻¹' (d.ker.support : Set X))ᶜ ∩ ((g ⁻¹ᵁ (U j).1 : Y.Opens) : Set Y) =
        (Y.basicOpen ((g.app (U j).1).hom (chart_eval24 i j H)) : Set Y) := by
  intro U H power Y g j
  have e := (divisorAtlas172 d i f N hN F a power).2.1 j
  have h : (g ⁻¹' (d.ker.support : Set X))ᶜ ∩ ((g ⁻¹ᵁ (U j).1 : Y.Opens) : Set Y) =
      ((g ⁻¹ᵁ X.basicOpen (chart_eval24 i j H) : Y.Opens) : Set Y) :=
    congrArg (fun A : Set X => g ⁻¹' A) e
  rw [Scheme.preimage_basicOpen] at h
  exact h
end Cartier473
