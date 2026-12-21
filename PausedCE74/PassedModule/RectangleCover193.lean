import AppChart182
import OpenGlue135
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem rectangleCover193 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {Y T : Scheme.{0}} (g : Y ⟶ X) (r : Y ⟶ T) {κ : Type} (V : κ → T.Opens),
    (∀ t : T, ∃ k, t ∈ V k) →
    let O : Y.Opens := g ⁻¹ᵁ (⟨(d.ker.support : Set X)ᶜ, d.ker.isClosed_supportSet.isOpen_compl⟩ : X.Opens)
    let W := fun b : ι × κ => g ⁻¹ᵁ (U b.1).1 ⊓ r ⁻¹ᵁ V b.2
    let L := fun b : ι × κ => Y.basicOpen
      ((g.appLE (U b.1).1 (W b) inf_le_left).hom (chart_eval24 i b.1 H))
    (∀ b, L b = O ⊓ W b) ∧ (∀ b, L b ≤ O) ∧ O ≤ iSup L := by
  intro U H power Y T g r κ V hv O W L
  have e (b : ι × κ) : L b = O ⊓ W b := by
    apply SetLike.coe_injective
    exact appChart182 d i f N hN F a power g b.1 (W b) inf_le_left
  refine ⟨e,fun b => (e b).le.trans inf_le_left,?_⟩
  intro y hy
  obtain ⟨j,hj⟩ := standard_cover09 S (i (g y))
  obtain ⟨k,hk⟩ := hv (r y)
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨(j,k),?_⟩
  rw [e]
  exact ⟨hy,hj,hk⟩
end Cartier473
