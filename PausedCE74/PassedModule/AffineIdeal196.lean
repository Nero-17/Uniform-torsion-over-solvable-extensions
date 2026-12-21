import EquationRegular194
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem affineIdeal196 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
      ∀ z : Γ(X,W.1), z ∈ (d.ker.ideal W) ^ (2*N) ↔
        ∃! t : Γ(X,W.1), chart_restrict26 i j W.1 hj H * t = z := by
  intro U H power witness W j hj z
  obtain ⟨eq,inj⟩ := equationRegular194 d i f N hN F a power witness W j hj
  rw [eq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,ht.symm,fun w hw => inj (hw.trans ht)⟩
  · rintro ⟨t,ht,_⟩
    exact ⟨t,ht.symm⟩
end Cartier473
