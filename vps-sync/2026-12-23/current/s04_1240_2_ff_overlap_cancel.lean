import s04_1240_2_ff_effective

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.FF1240
universe v
variable {S U : Scheme.{v}} {X Y : Over S} (q : X ⟶ Y) (u : U ⟶ S)

noncomputable def overlapTarget (Y : Over S) (u : U ⟶ S) : Over U :=
  Over.mk (pullback.snd Y.hom u)

/-- Use X ×_Y (Y ×_S U) as the iterated pullback model of X ×_S U. -/
noncomputable def overlapSource : Over U :=
  Over.mk (pullback.snd q.left (pullback.fst Y.hom u) ≫ pullback.snd Y.hom u)

noncomputable def overlapMap : overlapSource q u ⟶ overlapTarget Y u :=
  Over.homMk (pullback.snd q.left (pullback.fst Y.hom u)) rfl

variable [IsFinite q.left] [Flat q.left] [Surjective q.left]
  [LocallyOfFinitePresentation q.left]

theorem overlapEffective : EffectiveEpi (overlapMap q u) := by
  haveI : IsFinite (overlapMap q u).left := by
    change IsFinite (pullback.snd q.left (pullback.fst Y.hom u))
    infer_instance
  haveI : Flat (overlapMap q u).left := by
    change Flat (pullback.snd q.left (pullback.fst Y.hom u))
    infer_instance
  haveI : Surjective (overlapMap q u).left := by
    change Surjective (pullback.snd q.left (pullback.fst Y.hom u))
    infer_instance
  haveI : LocallyOfFinitePresentation (overlapMap q u).left := by
    change LocallyOfFinitePresentation (pullback.snd q.left (pullback.fst Y.hom u))
    infer_instance
  exact (Q473.FF1240.descent (overlapMap q u)).1

theorem overlap_cancel {Z : Over U} (a b : overlapTarget Y u ⟶ Z)
    (h : overlapMap q u ≫ a = overlapMap q u ≫ b) : a = b := by
  haveI : EffectiveEpi (overlapMap q u) := overlapEffective q u
  exact (cancel_epi (overlapMap q u)).mp h

end Q473.FF1240
