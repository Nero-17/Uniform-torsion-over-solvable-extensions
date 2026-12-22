import HilbertGlue
import Mathlib.AlgebraicGeometry.Properties

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v
variable {X : Scheme.{u}} (U : X.OpenCover.{v})

theorem hilbert_overlap_reduced [AlgebraicGeometry.IsReduced X] (i j : U.I₀) :
    AlgebraicGeometry.IsReduced (pullback (U.f i) (U.f j)) := by
  have : AlgebraicGeometry.IsReduced (U.X i) := isReduced_of_isOpenImmersion (U.f i)
  exact isReduced_of_isOpenImmersion (pullback.fst (U.f i) (U.f j))

theorem hilbert_lift_field_point {K : Type u} [Field K]
    (x : Spec (CommRingCat.of K) ⟶ X) :
    ∃ i : U.I₀, ∃ y : Spec (CommRingCat.of K) ⟶ U.X i, y ≫ U.f i = x := by
  let i := U.idx (x (IsLocalRing.closedPoint K))
  have sub : Set.range x ⊆ Set.range (U.f i) := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact U.covers _
  exact ⟨i, IsOpenImmersion.lift (U.f i) x sub, IsOpenImmersion.lift_fac _ _ _⟩

end Q473Plus.Effect.Payload
