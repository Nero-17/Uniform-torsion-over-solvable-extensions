import DivisorBase178
import PullRestriction178
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem baseSections178 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {Y : Scheme.{0}} (q : Y ⟶ B) {κ : Type} (V : κ → Y.Opens),
      (∀ y : Y, ∃ k, y ∈ V k) →
      let g := pullback.fst f q
      let W := fun b : ι × κ => g ⁻¹ᵁ (U b.1).1 ⊓ pullback.snd f q ⁻¹ᵁ V b.2
      (g ⁻¹' (d.ker.support : Set X))ᶜ =
        ⋃ b : ι × κ, ((pullback f q).basicOpen
          ((g.appLE (U b.1).1 (W b) inf_le_left).hom (chart_eval24 i b.1 H)) :
            Set ↥(pullback f q : Scheme.{0})) := by
  intro U H power Y q κ V hv g W
  refine (divisorBase178 d i f N hN F a power q V hv).trans ?_
  apply congrArg Set.iUnion
  funext b
  have h : g ⁻¹ᵁ X.basicOpen (chart_eval24 i b.1 H) ≤ g ⁻¹ᵁ (U b.1).1 := by
    intro z hz
    exact ((X.mem_basicOpen'' (chart_eval24 i b.1 H) (g z)).mp hz).1
  rw [pullRestriction178]
  unfold W
  rw [← inf_assoc, inf_eq_left.mpr h]
end Cartier473

