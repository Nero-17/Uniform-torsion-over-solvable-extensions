import StandardGlue135
import OverlapCriterion142
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem standardLift142 {X D S : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι)
    [IsClosedImmersion d] [IsClosedImmersion i] (N : ℕ) :
    let I := d.ker
    let n := 2 * N
    let U := fun j => cover06 i (standard_open09 S j)
    let Y := (I ^ n).subscheme
    let V := fun j => (I ^ n).subschemeι ⁻¹ᵁ (U j).1
    let f := (I ^ n).subschemeι
    ∀ a : ∀ j, Γ(X,(U j).1), (∀ j k,
      (X.presheaf.map (homOfLE (show (U j).1 ⊓ (U k).1 ≤ (U j).1 from inf_le_left)).op).hom (a j) -
      (X.presheaf.map (homOfLE (show (U j).1 ⊓ (U k).1 ≤ (U k).1 from inf_le_right)).op).hom (a k) ∈
        RingHom.ker (f.app ((U j).1 ⊓ (U k).1)).hom) →
      ∃! z : Γ(Y,⊤), ∀ j, (Y.presheaf.map (homOfLE (show V j ≤ ⊤ from le_top)).op).hom z =
        (f.app (U j).1).hom (a j) := by
  intro I n U Y V f a h
  obtain ⟨e, he, glue⟩ := standardGlue135 d i N
  let s := fun j => Ideal.Quotient.mk ((I.ideal (U j)) ^ n) (a j)
  have eq : ∀ j, e j (s j) = (f.app (U j).1).hom (a j) := fun j => he j (a j)
  have compat : ∀ j k,
      (Y.presheaf.map (homOfLE (show V j ⊓ V k ≤ V j from inf_le_left)).op).hom (e j (s j)) =
      (Y.presheaf.map (homOfLE (show V j ⊓ V k ≤ V k from inf_le_right)).op).hom (e k (s k)) := by
    intro j k
    rw [eq j, eq k]
    exact (overlapCriterion142 f (U j).1 (U k).1 (a j) (a k)).mp (h j k)
  obtain ⟨z,hz,uniq⟩ := glue s compat
  exact ⟨z, fun j => (hz j).trans (eq j), fun w hw => uniq w (fun j => (hw j).trans (eq j).symm)⟩
end Cartier473
