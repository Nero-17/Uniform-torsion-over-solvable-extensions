import MainIdealNeighborhood99
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem mainIdealNatural99 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
    ∀ x : X, ∃ (j : ι) (b u : Γ(X,(U j).1)), b ∈ d.ker.ideal (U j) ∧
      x ∈ X.basicOpen u ∧
      ∃ e : ∀ (W : X.affineOpens), W.1 ≤ X.basicOpen u →
          (Γ(X,W.1) ≃ₗ[Γ(X,W.1)] d.ker.ideal W),
        (∀ (W : X.affineOpens) (hw : W.1 ≤ X.basicOpen u) (t : Γ(X,W.1)),
          (e W hw t : Γ(X,W.1)) =
            (X.presheaf.map (homOfLE (hw.trans (X.basicOpen_le u))).op).hom b * t) ∧
        ∀ (W V : X.affineOpens) (hw : W.1 ≤ X.basicOpen u) (h : V.1 ≤ W.1)
          (t : Γ(X,W.1)),
          let r := (X.presheaf.map (homOfLE h).op).hom
          r (e W hw t : Γ(X,W.1)) = (e V (h.trans hw) (r t) : Γ(X,V.1)) := by
  classical
  intro U H power witness x
  obtain ⟨j,b,u,hb,hu,frames⟩ := mainIdealNeighborhood99 d i f N hN F a power witness x
  dsimp only at frames
  choose e he using frames
  refine ⟨j,b,u,hb,hu,e,he,?_⟩
  intro W V hw h t r
  rw [he,he,map_mul]
  apply congrArg (fun z : Γ(X,V.1) => z * r t)
  change X.presheaf.map (homOfLE h).op
    (X.presheaf.map (homOfLE (hw.trans (X.basicOpen_le u))).op b) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl
#print axioms mainIdealNatural99
end Cartier473
