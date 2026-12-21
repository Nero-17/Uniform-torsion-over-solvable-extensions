import RectangleOriginal230
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem rectangleRefine230 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
      ∀ (j : T) (L : P.Opens) (hl : L ≤ A),
        (Ideal.map (g.appLE W.1 L (hl.trans inf_le_left)).hom (d.ker.ideal W)) ^ (2*N) =
          Ideal.span ({(g.appLE (U j.val).1 L (hl.trans (h j))).hom (chart_eval24 i j.val H)} :
            Set Γ(P,L)) := by
  intro U H power witness Y q W V P g A T h t
  intro j L hl
  have e : (Ideal.map (g.appLE W.1 A inf_le_left).hom (d.ker.ideal W)) ^ (2*N) =
      Ideal.span ({t j} : Set Γ(P,A)) :=
    rectangleOriginal230 d i f N hN F a power witness q W V j
  let r := (P.presheaf.map (homOfLE hl).op).hom
  have hr : r.comp (g.appLE W.1 A inf_le_left).hom =
      (g.appLE W.1 L (hl.trans inf_le_left)).hom := by
    ext z
    exact appRefine182 g W.1 A inf_le_left z L hl
  have eq := congrArg (Ideal.map r) e
  rw [Ideal.map_pow, Ideal.map_map, hr, Ideal.map_span, Set.image_singleton] at eq
  have ht : r (t j) = (g.appLE (U j.val).1 L (hl.trans (h j))).hom (chart_eval24 i j.val H) :=
    appRefine182 g (U j.val).1 A (h j) (chart_eval24 i j.val H) L hl
  rw [ht] at eq
  exact eq
end Cartier473
