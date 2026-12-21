import Legendre473ActualSumGlobal

namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

theorem sum_open_restriction {K : Type} [Field K] [Algebra ℚ K] [CharZero K]
    (f : sumPairOpen →ₐ[ℚ] K)
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (V : (fieldTarget ⨯ fieldTarget).left.Opens)
    (u : fieldSource K ⟶ Over.mk (V.ι ≫ (fieldTarget ⨯ fieldTarget).hom))
    (s : Over.mk (V.ι ≫ (fieldTarget ⨯ fieldTarget).hom) ⟶ fieldTarget)
    (hu : u.left ≫ V.ι =
      (prod.lift (fieldChart (f.comp left)) (fieldChart (f.comp right))).left)
    (hs : u ≫ s = fieldChart (f.comp sumPairEval))
    (hV : V.ι ≫ plus.left = s.left) :
    let p := finiteEquiv K (f.comp left)
    let q := finiteEquiv K (f.comp right)
    prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
      fieldPoint ((pointEquiv K).symm
        (pointEquiv K (some p) + pointEquiv K (some q))) := by
  apply actual_sum_complete f plus
  rw [← hs]
  apply Over.OverMorphism.ext
  change (prod.lift (fieldChart (f.comp left)) (fieldChart (f.comp right))).left ≫
    plus.left = u.left ≫ s.left
  rw [← hu, Category.assoc, hV]

end Q473.Legendre473.SumOverlap
