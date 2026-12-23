import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.Kernel1240

universe u

/-- For multiplication m = [2N] and the zero sections zA and zB,
the kernel is the scheme pullback along zA. The argument works for
arbitrary scheme maps and does not require reduced test schemes. -/
theorem factor_and_vanish {S A B : Scheme.{u}}
    (m : A ⟶ A) (zA : S ⟶ A) (zB : S ⟶ B) (φ : A ⟶ B)
    (restrict_zero : pullback.fst m zA ≫ φ = pullback.snd m zA ≫ zB)
    {U : Scheme.{u}} (p : U ⟶ S) (x : U ⟶ A)
    (killed : x ≫ m = p ≫ zA) :
    (∃! t : U ⟶ pullback m zA,
      t ≫ pullback.fst m zA = x ∧ t ≫ pullback.snd m zA = p) ∧
      x ≫ φ = p ≫ zB := by
  let t : U ⟶ pullback m zA := pullback.lift x p killed
  have hx : t ≫ pullback.fst m zA = x := pullback.lift_fst _ _ _
  have hp : t ≫ pullback.snd m zA = p := pullback.lift_snd _ _ _
  constructor
  · refine ⟨t, ⟨hx, hp⟩, ?_⟩
    intro y hy
    exact pullback.hom_ext (hy.1.trans hx.symm) (hy.2.trans hp.symm)
  · calc
      x ≫ φ = (t ≫ pullback.fst m zA) ≫ φ := by rw [hx]
      _ = (t ≫ pullback.snd m zA) ≫ zB := by
        rw [Category.assoc, restrict_zero, Category.assoc]
      _ = p ≫ zB := by rw [hp]

end Q473.Kernel1240
