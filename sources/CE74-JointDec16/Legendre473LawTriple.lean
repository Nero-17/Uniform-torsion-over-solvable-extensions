import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.Variety.Law

theorem triple_reduced {K : Type} [Field K] (X : Over (Spec (.of K)))
    [GeometricallyReduced X.hom] [Smooth X.hom] :
    IsReduced (Limits.prod X (Limits.prod X X)).left := by
  haveI : IsReduced X.left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian X.hom
  haveI : IsLocallyNoetherian X.left :=
    LocallyOfFiniteType.isLocallyNoetherian X.hom
  haveI : IsReduced (Limits.prod X X).left :=
    isReduced_of_isOpenImmersion (Over.prodLeftIsoPullback X X).hom
  haveI : IsLocallyNoetherian (Limits.prod X X).left :=
    LocallyOfFiniteType.isLocallyNoetherian (Over.prodLeftIsoPullback X X).hom
  exact isReduced_of_isOpenImmersion
    (Over.prodLeftIsoPullback X (Limits.prod X X)).hom

end Q473.Variety.Law
