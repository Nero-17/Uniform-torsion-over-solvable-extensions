import FiberUnit194
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem fiberCancel195 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ {T : Scheme.{0}} (q : T ⟶ B) {κ : Type} (V : κ → T.Opens),
    (∀ t : T, ∃ k, t ∈ V k) →
    let Y : Scheme.{0} := pullback f q
    let g : Y ⟶ X := pullback.fst f q
    let r : Y ⟶ T := pullback.snd f q
    let O : Y.Opens := g ⁻¹ᵁ (⟨(d.ker.support : Set X)ᶜ, d.ker.isClosed_supportSet.isOpen_compl⟩ : X.Opens)
    let W := fun b : ι × κ => g ⁻¹ᵁ (U b.1).1 ⊓ r ⁻¹ᵁ V b.2
    let L := fun b : ι × κ => Y.basicOpen
      ((g.appLE (U b.1).1 (W b) inf_le_left).hom (chart_eval24 i b.1 H))
    ∃ sub : ∀ b, L b ≤ O, ∀ z : Γ(Y,O),
      (∀ b, IsUnit ((Y.presheaf.map (homOfLE (sub b)).op).hom z)) →
      ∀ (n : ℕ) (a : Γ(Y,O)), ∃! w : Γ(Y,O), z ^ n * w = a := by
  intro U H power T q κ V hv Y g r O W L
  obtain ⟨sub,h⟩ := fiberUnit194 d i f N hN F a power q V hv
  refine ⟨sub,?_⟩
  intro z hz n y
  obtain ⟨u,hu,_⟩ := (h z hz).1
  have hzn : IsUnit (z ^ n) := (show IsUnit z from ⟨u,hu⟩).pow n
  obtain ⟨v,hv'⟩ := hzn.exists_right_inv
  have e : z ^ n * (v * y) = y := by rw [← mul_assoc, hv', one_mul]
  exact ⟨v * y,e,fun w hw => hzn.mul_left_cancel (hw.trans e.symm)⟩
end Cartier473
