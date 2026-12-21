import EquationRegular194
import MainFactorPoint99
import MainFactorAffine99
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem mainIdealNeighborhood99 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
      ∀ (W : X.affineOpens) (hw : W.1 ≤ X.basicOpen u),
        let r := (X.presheaf.map (homOfLE (hw.trans (X.basicOpen_le u))).op).hom
        ∃ e : Γ(X,W.1) ≃ₗ[Γ(X,W.1)] d.ker.ideal W, ∀ t, (e t : Γ(X,W.1)) = r b * t := by
  intro U H power witness x
  obtain ⟨j,hj⟩ := standard_cover09 S (i x)
  have hx : x ∈ (U j).1 := hj
  haveI : AlgebraicGeometry.IsReduced X := reduced_of_smooth f
  have avoid : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((d.ker ^ (2*N)).support : Set X) := by
    intro C hC incl
    obtain ⟨y,hy,k,hk,hn⟩ := witness C hC
    exact residueOff158 (d.ker ^ (2*N)) (U k) (chart_eval24 i k H) (power k)
      y hk hn (incl hy)
  have reg := sectionRegular164 (d.ker ^ (2*N)) (U j) (chart_eval24 i j H) (power j) avoid
  obtain ⟨b,hb,c,hc,u,hu,eq⟩ := factorPoint99 (U j) (d.ker.ideal (U j)) (2*N)
    (by omega) (chart_eval24 i j H) (power j) reg x hx
  refine ⟨j,b,u,hb,hu,?_⟩
  intro W hw
  have sub : W ≤ U j := hw.trans (X.basicOpen_le u)
  exact factorAffine99 d.ker (U j) (2*N) (by omega) (chart_eval24 i j H) b c u
    (power j) hb hc eq W hw (equationRegular194 d i f N hN F a power witness W j sub).2
#print axioms mainIdealNeighborhood99
end Cartier473
