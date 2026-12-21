import MainIdealAvoid101
import MainCoordRestrict101
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem mainIdealCover101 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
            (z : d.ker.ideal W) (y : d.ker.ideal V),
            let r := (X.presheaf.map (homOfLE h).op).hom
            r (z : Γ(X,W.1)) = (y : Γ(X,V.1)) ↔
              r ((e W hw).symm z) = (e V (h.trans hw)).symm y := by
  classical
  intro U H power avoid
  choose j b u data using mainIdealAvoid101 d i f N hN F a power avoid
  refine ⟨j,b,u,fun x => (data x).1,?_,?_⟩
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,(data x).2.1⟩
  · intro x
    obtain ⟨e,read,nat⟩ := (data x).2.2
    refine ⟨(data x).2.1,e,?_,?_⟩
    · intro W hw
      rw [read,mul_one]
    · intro W V hw h z y r
      exact Q473Plus.Cad.ideal_coord_restrict101 (e W hw) (e V (h.trans hw)) r
        (nat W V hw h) z y
#print axioms mainIdealCover101
end Cartier473
