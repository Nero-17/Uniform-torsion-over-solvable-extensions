import ChartGerm162
import DivisorRatio162
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem overlapRatio162 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
    ∀ (x : X) (V : X.affineOpens) (hx : x ∈ V.1),
      let J := Ideal.map (X.presheaf.germ V.1 x hx).hom (d.ker.ideal V)
      let T := {j // x ∈ (U j).1}
      let h := fun j : T => (X.presheaf.germ (U j.val).1 x j.property).hom (chart_eval24 i j.val H)
      ∃ e : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] J,
      ∃ u : T → (X.presheaf.stalk x)ˣ,
        (∀ j, (e 1 : X.presheaf.stalk x) ^ (2*N) = (u j : X.presheaf.stalk x) * h j) ∧
        ∀ (j k : T) (W : X.Opens) (hj : W ≤ (U j.val).1) (hk : W ≤ (U k.val).1)
          (hw : x ∈ W) (v : Γ(X,W)ˣ),
          chart_restrict26 i j.val W hj H = (v : Γ(X,W)) * chart_restrict26 i k.val W hk H →
          Units.map (X.presheaf.germ W x hw).hom.toMonoidHom v = (u j)⁻¹ * u k := by
  intro U H power witness x V hx J T h
  obtain ⟨e,u,he,ratio,_⟩ := divisorRatio162 d i f N hN F a power witness x V hx
  refine ⟨e,u,he,?_⟩
  intro j k W hj hk hw v hv
  exact (ratio j k _).mp (chartGermUnit162 i j.val k.val W hj hk x hw H v hv)
end Cartier473
