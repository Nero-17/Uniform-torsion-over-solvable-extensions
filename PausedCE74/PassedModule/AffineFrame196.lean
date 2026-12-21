import EquationRegular194
import EquationUnits194
import AffineIdeal196
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem affineFrame196 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
    ∀ (W : X.affineOpens),
      let T := {j // W ≤ U j}
      let s := fun j : T => chart_restrict26 i j.val W.1 j.property H
      ∃ u : T → T → Γ(X,W.1)ˣ,
        (∀ j k, s j = (u j k : Γ(X,W.1)) * s k) ∧
        (∀ j k l, u j l = u j k * u k l) ∧
        ∀ z : Γ(X,W.1), z ∈ (d.ker.ideal W) ^ (2*N) →
          ∃! c : T → Γ(X,W.1), (∀ j, s j * c j = z) ∧
            ∀ j k, c k = (u j k : Γ(X,W.1)) * c j := by
  intro U H power witness W T s
  obtain ⟨u,hu,hc,_⟩ := equationUnits194 d i f N hN F a power witness W
  refine ⟨u,hu,hc,?_⟩
  intro z hz
  have h (j : T) : ∃! t : Γ(X,W.1), s j * t = z :=
    (affineIdeal196 d i f N hN F a power witness W j.val j.property z).mp hz
  choose c he using fun j => (h j).exists
  refine ⟨c,⟨he,?_⟩,?_⟩
  · intro j k
    apply (h k).unique (he k)
    change s k * ((u j k : Γ(X,W.1)) * c j) = z
    rw [← mul_assoc,mul_comm (s k),← hu j k,he j]
  · intro b hb
    funext j
    exact (h j).unique (hb.1 j) (he j)
end Cartier473
