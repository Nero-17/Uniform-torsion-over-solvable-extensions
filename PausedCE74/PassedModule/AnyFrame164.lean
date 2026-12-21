import ActualTransition164
import FrameChange164
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
theorem framePower168 {R : Type*} [CommRing R] {x y z : R} (v u : Rˣ) (n : ℕ)
    (hv : y = (v : R) * x) (he : x ^ n = (u : R) * z) :
    y ^ n = (↑(v ^ n * u) : R) * z := by
  rw [hv, mul_pow, he]
  simp [mul_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem anyFrame164 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
      ∀ e : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] J,
      ∃ u : T → (X.presheaf.stalk x)ˣ,
        (∀ j, (e 1 : X.presheaf.stalk x) ^ (2*N) = (u j : X.presheaf.stalk x) * h j) ∧
        ∀ (j k : T) (W : X.affineOpens) (hj : W ≤ U j.val) (hk : W ≤ U k.val)
          (hw : x ∈ W.1), ∃! v : Γ(X,W.1)ˣ,
          chart_restrict26 i j.val W.1 hj H = (v : Γ(X,W.1)) * chart_restrict26 i k.val W.1 hk H ∧
          Units.map (X.presheaf.germ W.1 x hw).hom.toMonoidHom v = (u j)⁻¹ * u k := by
  intro U H power witness x V hx J T h E
  obtain ⟨e,u,he,ratio⟩ := actualTransition164 d i f N hN F a power witness x V hx
  obtain ⟨v,hv,_⟩ := frameChange164 e E
  refine ⟨fun j => v ^ (2*N) * u j, ?_, ?_⟩
  · intro j
    exact framePower168 v (u j) (2*N) hv (he j)
  · intro j k W hj hk hw
    rw [ratioChange164]
    exact ratio j k W hj hk hw
end Cartier473
