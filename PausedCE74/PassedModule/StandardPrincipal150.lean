import ChartUnit146
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem standardPrincipal150 {X D S : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι)
    [IsClosedImmersion d] [IsClosedImmersion i] (N : ℕ) :
    let I := d.ker
    let n := 2 * N
    let U := fun j => cover06 i (standard_open09 S j)
    let Y := (I ^ n).subscheme
    let V := fun j => (I ^ n).subschemeι ⁻¹ᵁ (U j).1
    let f := (I ^ n).subschemeι
    ∀ H : MvPolynomial ι Γ(S,⊤),
    (∀ j, (I.ideal (U j)) ^ n = Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    ∀ (p : ι → MvPolynomial ι Γ(S,⊤)) (κ : ι → ι → Type)
      (W : ∀ j k, κ j k → X.affineOpens)
      (sub : ∀ j k t, (W j k t).1 ≤ (U j).1 ⊓ (U k).1),
      (∀ j k, (U j).1 ⊓ (U k).1 ≤ iSup (fun t => (W j k t).1)) →
      (∀ j k t, chart_restrict26 i j (W j k t).1 ((sub j k t).trans inf_le_left) H ∣
        chart_restrict26 i j (W j k t).1 ((sub j k t).trans inf_le_left) (p j) -
        chart_restrict26 i k (W j k t).1 ((sub j k t).trans inf_le_right) (p k)) →
      ∃! z : Γ(Y,⊤), ∀ j, (Y.presheaf.map (homOfLE (show V j ≤ ⊤ from le_top)).op).hom z =
        (f.app (U j).1).hom (chart_eval24 i j (p j)) := by
  intro I n U Y V f H eq p κ W sub cov hd
  apply standardRefinement142 d i N p κ W sub cov
  intro j k t
  have e := chartSpan146 d i N j H (W j k t)
    (show W j k t ≤ U j from (sub j k t).trans inf_le_left) (eq j)
  rw [← e, Ideal.mem_span_singleton]
  exact hd j k t
end Cartier473
