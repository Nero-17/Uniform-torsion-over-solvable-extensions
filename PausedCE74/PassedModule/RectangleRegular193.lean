import RectangleCover193
import OpenGlue135
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem rectangleRegular193 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
    ∃ sub : ∀ b, L b ≤ O,
      (∀ x y : Γ(Y,O), (∀ b, (Y.presheaf.map (homOfLE (sub b)).op).hom x =
        (Y.presheaf.map (homOfLE (sub b)).op).hom y) → x = y) ∧
      (∀ a : Γ(Y,O), (∀ b, Function.Injective (fun z : Γ(Y,L b) =>
        (Y.presheaf.map (homOfLE (sub b)).op).hom a * z)) →
        Function.Injective (fun z : Γ(Y,O) => a * z)) := by
  intro U H power Y T g r κ V hv O W L
  obtain ⟨_,sub,cov⟩ := rectangleCover193 d i f N hN F a power g r V hv
  exact ⟨sub,openDetect135 O L sub cov,openRegular135 O L sub cov⟩
end Cartier473
