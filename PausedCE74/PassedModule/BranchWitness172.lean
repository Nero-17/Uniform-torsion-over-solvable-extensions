import SupportAtlas172
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem branchWitness172 {X D S : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (N : ℕ) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ C : Set X, (¬ C ⊆ ((d.ker ^ (2*N)).support : Set X)) ↔
      ∃ x ∈ C, ∃ j, ∃ hx : x ∈ (U j).1,
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
          ((X.presheaf.germ (U j).1 x hx).hom (chart_eval24 i j H)) ≠ 0 := by
  intro U H power C
  constructor
  · intro avoid
    obtain ⟨x,hx,hout⟩ := Set.not_subset.mp avoid
    obtain ⟨j,hj⟩ := standard_cover09 S (i x)
    refine ⟨x,hx,j,hj,?_⟩
    intro hz
    have hu := unit_off_support X (d.ker ^ (2*N)) (U j) (chart_eval24 i j H)
      (power j) x hout hj
    exact (show ¬ IsUnit ((X.presheaf.germ (U j).1 x hj).hom (chart_eval24 i j H))
      from Ideal.Quotient.eq_zero_iff_mem.mp hz) hu
  · rintro ⟨x,hx,j,hj,hn⟩ incl
    exact residueOff158 (d.ker ^ (2*N)) (U j) (chart_eval24 i j H)
      (power j) x hj hn (incl hx)
end Cartier473
