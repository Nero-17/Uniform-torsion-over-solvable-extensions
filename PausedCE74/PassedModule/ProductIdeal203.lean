import ProductChart203
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem productIdeal203 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
    ∀ {Y : Scheme.{0}} (q : Y ⟶ B) (W : X.affineOpens) (V : Y.Opens),
      let P : Scheme.{0} := pullback f q
      let g : P ⟶ X := pullback.fst f q
      let A := g ⁻¹ᵁ W.1 ⊓ pullback.snd f q ⁻¹ᵁ V
      let T := {j // W ≤ U j}
      let h : ∀ j : T, A ≤ g ⁻¹ᵁ (U j.val).1 :=
        fun j _ hx => j.property hx.1
      let t := fun j : T => (g.appLE (U j.val).1 A (h j)).hom (chart_eval24 i j.val H)
      ∀ (j : T) (n : ℕ), Ideal.span ({(t j) ^ n} : Set Γ(P,A)) =
        Ideal.map (g.appLE W.1 A inf_le_left).hom (((d.ker.ideal W) ^ (2*N)) ^ n) := by
  intro U H power witness Y q W V P g A T h t
  intro j n
  have eq := (equationRegular194 d i f N hN F a power witness W j.val j.property).1
  have ht : t j = (g.appLE W.1 A inf_le_left).hom
      (chart_restrict26 i j.val W.1 j.property H) :=
    productChart203 d i f N hN F a power witness q W V j
  rw [eq, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, ht]
end Cartier473
