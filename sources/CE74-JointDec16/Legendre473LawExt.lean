import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q473.Variety.Law

variable {K : Type} [Field K]

theorem ext_reduced (T X : Over (Spec (.of K))) [IsReduced T.left] [IsSeparated X.hom]
    (f g : T ⟶ X)
    (h : ∀ (L : Type) [Field L] (s : Spec (.of L) ⟶ Spec (.of K))
      (u : Over.mk s ⟶ T), u ≫ f = u ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  refine ext_of_fromSpecResidueField_eq f.left g.left X.hom Set.univ dense_univ ?_
    ((Over.w f).trans (Over.w g).symm)
  intro x _
  let u : Over.mk (T.left.fromSpecResidueField x ≫ T.hom) ⟶ T :=
    Over.homMk (T.left.fromSpecResidueField x) rfl
  exact congrArg (fun z => z.left) (h _ _ u)

end Q473.Variety.Law
