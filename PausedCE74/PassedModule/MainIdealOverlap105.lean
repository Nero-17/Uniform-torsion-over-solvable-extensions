import MainIdealRestrict105
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
theorem mainIdealOverlap105
    (X : Scheme.{0}) (D : X.IdealSheafData) (O : X.Opens)
    (e : ∀ W : X.affineOpens, W.1 ≤ O →
      (Γ(X, W.1) ≃ₗ[Γ(X, W.1)] D.ideal W))
    (nat : ∀ (W V : X.affineOpens) (hw : W.1 ≤ O)
      (h : V.1 ≤ W.1) (z : D.ideal W),
      (X.presheaf.map (homOfLE h).op).hom ((e W hw).symm z) =
        (e V (h.trans hw)).symm (idealRes105 D W V h z))
    (W W' V : X.affineOpens)
    (hw : W.1 ≤ O) (hw' : W'.1 ≤ O)
    (h : V.1 ≤ W.1) (h' : V.1 ≤ W'.1)
    (z : D.ideal W) (z' : D.ideal W') :
    (X.presheaf.map (homOfLE h).op).hom ((e W hw).symm z) =
      (X.presheaf.map (homOfLE h').op).hom ((e W' hw').symm z') ↔
    idealRes105 D W V h z = idealRes105 D W' V h' z' := by
  rw [nat W V hw h z, nat W' V hw' h' z']
  exact (e V (h.trans hw)).symm.injective.eq_iff

set_option backward.isDefEq.respectTransparency false in
theorem mainIdealMatching105 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
          ∀ (W W' V : X.affineOpens)
            (hw : W.1 ≤ X.basicOpen (u x)) (hw' : W'.1 ≤ X.basicOpen (u x))
            (h : V.1 ≤ W.1) (h' : V.1 ≤ W'.1)
            (z : d.ker.ideal W) (z' : d.ker.ideal W'),
            (X.presheaf.map (homOfLE h).op).hom ((e W hw).symm z) =
              (X.presheaf.map (homOfLE h').op).hom ((e W' hw').symm z') ↔
            idealRes105 d.ker W V h z = idealRes105 d.ker W' V h' z' := by
  intro U H power avoid
  obtain ⟨j,b,u,hb,cover,frames⟩ := mainIdealRestrict105 d i f N hN F a power avoid
  refine ⟨j,b,u,hb,cover,?_⟩
  intro x
  obtain ⟨hx,e,read,nat⟩ := frames x
  exact ⟨hx,e,read,mainIdealOverlap105 X d.ker (X.basicOpen (u x)) e nat⟩
#print axioms mainIdealMatching105
end Cartier473
