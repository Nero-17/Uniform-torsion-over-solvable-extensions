import TateNative125Chart
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.Etale
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables

theorem schemeFpqc130 {B : Scheme} (T U : Over B)
    [Etale U.hom] [Surjective U.hom] :
    EffectiveEpi (pullback.fst T.hom U.hom) := by
  letI : Etale (pullback.fst T.hom U.hom) := inferInstance
  letI : Surjective (pullback.fst T.hom U.hom) := inferInstance
  letI : Flat (pullback.fst T.hom U.hom) := inferInstance
  letI : LocallyOfFinitePresentation (pullback.fst T.hom U.hom) := inferInstance
  infer_instance

end Q473Plus.Effect.RankTables
