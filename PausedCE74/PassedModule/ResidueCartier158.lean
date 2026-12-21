import HyperplaneCartier150
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

theorem residueOff158 {X : Scheme.{0}} (I : X.IdealSheafData)
    (U : X.affineOpens) (s : Γ(X,U.1)) (eq : I.ideal U = Ideal.span {s})
    (x : X) (hx : x ∈ U.1)
    (hne : Ideal.Quotient.mk (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
      ((X.presheaf.germ U.1 x hx).hom s) ≠ 0) : x ∉ I.support := by
  have hu : IsUnit ((X.presheaf.germ U.1 x hx).hom s) := by
    by_contra hn
    exact hne (Ideal.Quotient.eq_zero_iff_mem.mpr hn)
  intro h
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hx, eq,
    X.zeroLocus_span, X.zeroLocus_singleton] at h
  exact h ((X.mem_basicOpen s x hx).mpr hu)

set_option backward.isDefEq.respectTransparency false in
theorem residueCartier158 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
      ∃ b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ V.1 x hx).hom (d.ker.ideal V) = Ideal.span {b} ∧
        Function.Injective (fun t : X.presheaf.stalk x => b * t) := by
  intro U H power witness
  apply hyperplaneCartier150 d i f N hN F a power
  intro C hC incl
  obtain ⟨x,hx,j,hj,hn⟩ := witness C hC
  exact residueOff158 (d.ker ^ (2*N)) (U j) (chart_eval24 i j H) (power j)
    x hj hn (incl hx)
end Cartier473
