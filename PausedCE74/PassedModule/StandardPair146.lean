import StandardRefinement142
import PowerWitness146
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem standardPair146 {X D S : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι)
    [IsClosedImmersion d] [IsClosedImmersion i] (N : ℕ) :
    let I := d.ker
    let n := 2 * N
    let U := fun j => cover06 i (standard_open09 S j)
    let Y := (I ^ n).subscheme
    let V := fun j => (I ^ n).subschemeι ⁻¹ᵁ (U j).1
    let f := (I ^ n).subschemeι
    ∀ (p : ι → MvPolynomial ι Γ(S,⊤)) (κ : ι → ι → Type)
      (W : ∀ j k, κ j k → X.affineOpens)
      (sub : ∀ j k t, (W j k t).1 ≤ (U j).1 ⊓ (U k).1),
      (∀ j k, (U j).1 ⊓ (U k).1 ≤ iSup (fun t => (W j k t).1)) →
      (∀ j k t, ∃ a b c : Γ(X,(W j k t).1), a ∈ I.ideal (W j k t) ∧ b ∈ I.ideal (W j k t) ∧
        chart_restrict26 i j (W j k t).1 ((sub j k t).trans inf_le_left) (p j) -
        chart_restrict26 i k (W j k t).1 ((sub j k t).trans inf_le_right) (p k) = a ^ N * b ^ N * c) →
      ∃! z : Γ(Y,⊤), ∀ j, (Y.presheaf.map (homOfLE (show V j ≤ ⊤ from le_top)).op).hom z =
        (f.app (U j).1).hom (chart_eval24 i j (p j)) := by
  intro I n U Y V f p κ W sub cov h
  apply standardRefinement142 d i N p κ W sub cov
  intro j k t
  obtain ⟨a,b,c,ha,hb,e⟩ := h j k t
  rw [e]
  exact pairPower146 _ N a b c ha hb
end Cartier473
