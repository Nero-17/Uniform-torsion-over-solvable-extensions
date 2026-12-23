import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.S04.InverseGlue

universe u v

set_option backward.isDefEq.respectTransparency false in
theorem glue {A S : Scheme.{u}} (p : A ⟶ S) (U : Scheme.OpenCover.{v} S)
    (a : ∀ j, pullback p (U.f j) ⟶ pullback p (U.f j))
    (hOver : ∀ j, a j ≫ pullback.snd p (U.f j) = pullback.snd p (U.f j))
    (agree : ∀ j k,
      pullback.fst (pullback.fst p (U.f j)) (pullback.fst p (U.f k)) ≫
        a j ≫ pullback.fst p (U.f j) =
      pullback.snd (pullback.fst p (U.f j)) (pullback.fst p (U.f k)) ≫
        a k ≫ pullback.fst p (U.f k)) :
    ∃! i : A ⟶ A, ∃ hi : i ≫ p = p, ∀ j,
      pullback.lift (pullback.fst p (U.f j) ≫ i) (pullback.snd p (U.f j))
        (show (pullback.fst p (U.f j) ≫ i) ≫ p = pullback.snd p (U.f j) ≫ U.f j by
          rw [Category.assoc, hi, pullback.condition]) = a j := by
  let W : Scheme.OpenCover.{v} A := U.pullback₁ p
  let b : ∀ j, W.X j ⟶ A := fun j => a j ≫ pullback.fst p (U.f j)
  let i := W.glueMorphisms b agree
  have loc (j : U.I₀) : pullback.fst p (U.f j) ≫ i = a j ≫ pullback.fst p (U.f j) :=
    W.ι_glueMorphisms b agree j
  have hi : i ≫ p = p := by
    apply W.hom_ext
    intro j
    change pullback.fst p (U.f j) ≫ i ≫ p = pullback.fst p (U.f j) ≫ p
    rw [← Category.assoc, loc, Category.assoc, pullback.condition, ← Category.assoc, hOver]
  refine ⟨i, ⟨hi, ?_⟩, ?_⟩
  · intro j
    apply pullback.hom_ext
    · rw [pullback.lift_fst, loc]
    · rw [pullback.lift_snd, hOver]
  · rintro t ⟨ht, e⟩
    apply W.hom_ext
    intro j
    change pullback.fst p (U.f j) ≫ t = pullback.fst p (U.f j) ≫ i
    have h := congrArg (fun z : pullback p (U.f j) ⟶ pullback p (U.f j) => z ≫ pullback.fst p (U.f j)) (e j)
    rw [loc]
    simpa only [pullback.lift_fst] using h

end Q473.S04.InverseGlue
