import DivisorFrame158
import FrameChange164
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem originalFrame197 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
      let R := X.presheaf.stalk x
      let E := R ≃ₗ[R] J
      ∃ e : E, (∀ z : R, z ∈ J ↔ ∃! t : R, t * (e 1 : R) = z) ∧
        ∀ j, ∀ hj : x ∈ (U j).1, ∃! u : Rˣ,
          (e 1 : R) ^ (2*N) = (u : R) *
            (X.presheaf.germ (U j).1 x hj).hom (chart_eval24 i j H) := by
  intro U H power witness x V hx J R E
  obtain ⟨e,he⟩ := divisorFrame158 d i f N hN F a power witness x V hx
  refine ⟨e,?_,he⟩
  intro z
  constructor
  · intro hz
    obtain ⟨t,ht⟩ := e.surjective ⟨z,hz⟩
    have eq : t * (e 1 : R) = z := by rw [← frameApply164 e t,ht]
    refine ⟨t,eq,?_⟩
    intro w hw
    apply e.injective
    apply Subtype.ext
    exact (frameApply164 e w).trans (hw.trans (eq.symm.trans (frameApply164 e t).symm))
  · rintro ⟨t,ht,_⟩
    rw [← ht]
    exact J.mul_mem_left t (e 1).property
end Cartier473
