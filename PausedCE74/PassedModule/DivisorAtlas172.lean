import SupportAtlas172
import SupportStalk168
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem divisorAtlas172 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    (d.ker.support : Set X)ᶜ = ⋃ j, (X.basicOpen (chart_eval24 i j H) : Set X) ∧
    (∀ j, (d.ker.support : Set X)ᶜ ∩ ((U j).1 : Set X) =
      (X.basicOpen (chart_eval24 i j H) : Set X)) ∧
    (∀ j k, (X.basicOpen (chart_eval24 i j H) : Set X) ∩ ((U k).1 : Set X) =
      (X.basicOpen (chart_eval24 i k H) : Set X) ∩ ((U j).1 : Set X)) := by
  intro U H power
  have cover : ∀ x : X, ∃ j, x ∈ (U j).1 := by
    intro x
    obtain ⟨j,hj⟩ := standard_cover09 S (i x)
    exact ⟨j,hj⟩
  have e : (d.ker.support : Set X) = ((d.ker ^ (2*N)).support : Set X) := by
    ext x
    obtain ⟨j,hj⟩ := cover x
    exact (supportPower168 d.ker x (U j) hj (2*N) (by omega)).symm
  rw [e]
  exact supportAtlas172 (d.ker ^ (2*N)) U (fun j => chart_eval24 i j H) cover power
end Cartier473
