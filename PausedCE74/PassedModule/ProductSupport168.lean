import AnyFrame164
import SupportFrame168
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem productSupport168 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
      ∀ j : T, (x ∈ (d.ker ^ (2*N)).support ↔ J ≠ ⊤) ∧
        (J ≠ ⊤ ↔ ¬ IsUnit (h j)) ∧
        (J ≠ ⊤ ↔ ¬ IsUnit (e 1 : X.presheaf.stalk x)) := by
  intro U H power witness x V hx J T h e j
  obtain ⟨u,he,_⟩ := anyFrame164 d i f N hN F a power witness x V hx e
  have hne : J ≠ ⊤ ↔ ¬ IsUnit (h j) :=
    frameNonunit168 e (n := 2*N) (by omega) (u j) (he j)
  refine ⟨?_,hne,(not_congr (frameTop168 e)).symm⟩
  have eq : (d.ker ^ (2*N)).ideal (U j.val) =
      Ideal.span ({chart_eval24 i j.val H} : Set Γ(X,(U j.val).1)) := power j.val
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U j.val) j.property,
    eq, X.zeroLocus_span, X.zeroLocus_singleton]
  exact (not_congr (X.mem_basicOpen (chart_eval24 i j.val H) x j.property)).trans hne.symm
end Cartier473
