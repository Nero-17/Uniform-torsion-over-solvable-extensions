import ActualTransition164
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem equationRegular194 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
    ∀ (W : X.affineOpens) (j : ι) (hj : W ≤ U j),
      (d.ker.ideal W) ^ (2*N) = Ideal.span ({chart_restrict26 i j W.1 hj H} : Set Γ(X,W.1)) ∧
      Function.Injective (fun t : Γ(X,W.1) => chart_restrict26 i j W.1 hj H * t) := by
  intro U H power witness W j hj
  haveI : AlgebraicGeometry.IsReduced X := reduced_of_smooth f
  have avoid : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((d.ker ^ (2*N)).support : Set X) := by
    intro C hC incl
    obtain ⟨y,hy,j,hj,hn⟩ := witness C hC
    exact residueOff158 (d.ker ^ (2*N)) (U j) (chart_eval24 i j H) (power j)
      y hj hn (incl hy)
  have eq := (chartSpan146 d i N j H W hj (power j)).symm
  exact ⟨eq,sectionRegular164 (d.ker ^ (2*N)) W _ eq avoid⟩
end Cartier473
