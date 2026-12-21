import MainIdealCover101
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
noncomputable def idealRes105 {X : Scheme.{0}} (D : X.IdealSheafData)
    (W V : X.affineOpens) (h : V.1 ≤ W.1) (z : D.ideal W) : D.ideal V :=
  ⟨(X.presheaf.map (homOfLE h).op).hom (z : Γ(X,W.1)), by
    have eq : Ideal.map (X.presheaf.map (homOfLE h).op).hom (D.ideal W) = D.ideal V :=
      D.map_ideal (show V ≤ W from h)
    rw [← eq]
    exact Ideal.mem_map_of_mem _ z.property⟩

set_option backward.isDefEq.respectTransparency false in
theorem mainIdealRestrict105 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    (∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((d.ker ^ (2*N)).support : Set X)) →
    ∃ (j : X → ι) (b u : ∀ x : X, Γ(X,(U (j x)).1)),
      (∀ x, b x ∈ d.ker.ideal (U (j x))) ∧
      (⋃ x, (X.basicOpen (u x) : Set X)) = Set.univ ∧
      ∀ x : X, x ∈ X.basicOpen (u x) ∧
        ∃ e : ∀ (W : X.affineOpens), W.1 ≤ X.basicOpen (u x) →
          (Γ(X,W.1) ≃ₗ[Γ(X,W.1)] d.ker.ideal W),
          (∀ (W : X.affineOpens) (hw : W.1 ≤ X.basicOpen (u x)),
            (e W hw 1 : Γ(X,W.1)) =
              (X.presheaf.map (homOfLE (hw.trans (X.basicOpen_le (u x)))).op).hom (b x)) ∧
          ∀ (W V : X.affineOpens) (hw : W.1 ≤ X.basicOpen (u x)) (h : V.1 ≤ W.1)
            (z : d.ker.ideal W),
            (X.presheaf.map (homOfLE h).op).hom ((e W hw).symm z) =
              (e V (h.trans hw)).symm (idealRes105 d.ker W V h z) := by
  intro U H power avoid
  obtain ⟨j,b,u,hb,cover,frames⟩ := mainIdealCover101 d i f N hN F a power avoid
  refine ⟨j,b,u,hb,cover,?_⟩
  intro x
  obtain ⟨hx,e,read,nat⟩ := frames x
  refine ⟨hx,e,read,?_⟩
  intro W V hw h z
  exact (nat W V hw h z (idealRes105 d.ker W V h z)).mp rfl
#print axioms mainIdealRestrict105
end Cartier473
