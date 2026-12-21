import StandardLift142
import AffineKernel142
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem standardRefinement142 {X D S : Scheme.{0}} [IsAffine S] {ι : Type}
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
      (∀ j k t, chart_restrict26 i j (W j k t).1 ((sub j k t).trans inf_le_left) (p j) -
        chart_restrict26 i k (W j k t).1 ((sub j k t).trans inf_le_right) (p k) ∈
          (I.ideal (W j k t)) ^ n) →
      ∃! z : Γ(Y,⊤), ∀ j, (Y.presheaf.map (homOfLE (show V j ≤ ⊤ from le_top)).op).hom z =
        (f.app (U j).1).hom (chart_eval24 i j (p j)) := by
  intro I n U Y V f p κ W sub cov h
  apply standardLift142 d i N (fun j => chart_eval24 i j (p j))
  intro j k
  apply (affineKernel142 I n _ (W j k) (sub j k) (cov j k) _).mpr
  intro t
  rw [map_sub]
  change (X.presheaf.map (homOfLE (sub j k t)).op).hom
      (chart_restrict26 i j ((U j).1 ⊓ (U k).1) inf_le_left (p j)) -
    (X.presheaf.map (homOfLE (sub j k t)).op).hom
      (chart_restrict26 i k ((U j).1 ⊓ (U k).1) inf_le_right (p k)) ∈ _
  rw [chartRefine113, chartRefine113]
  exact h j k t
end Cartier473
