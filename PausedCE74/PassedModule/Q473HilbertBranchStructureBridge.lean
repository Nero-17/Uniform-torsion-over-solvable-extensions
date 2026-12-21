import Q473HilbertBranchStalkMap
import Q473HilbertStructureScalar
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbertPointStalkMap_eq473 {B Y : Scheme.{0}} (f : B ⟶ Y)
    (x : B) (y : Y) (h : f x = y) :
    (hilbertPointStalkMap473 f x y h).hom = hilbertStalkAt473 f x y h := by
  subst y
  rfl

theorem hilbertBranchStalkMap_scalar473 {K : Type} [Field K]
    {B Y : Scheme.{0}} [IsIntegral B] [IsIntegral Y] (f : B ⟶ Y)
    (p : Y ⟶ Spec (.of K)) (q : B ⟶ Spec (.of K))
    (baseEq : f ≫ p = q) (hit : f (genericPoint B) = genericPoint Y) (a : K) :
    letI := hilbertStructureAlgebra473 p
    letI := hilbertStructureAlgebra473 q
    hilbertBranchStalkMap473 f hit (algebraMap K Y.functionField a) =
      algebraMap K B.functionField a := by
  subst q
  have h := DFunLike.congr_fun
    (hilbertPointStalkMap_eq473 f (genericPoint B) (genericPoint Y) hit)
    (hilbertScalarAt473 p (genericPoint Y) a)
  exact h.trans (hilbertStalkAt_scalar473 f p (genericPoint B) (genericPoint Y) hit a)
end Q473Plus.Effect.Payload
