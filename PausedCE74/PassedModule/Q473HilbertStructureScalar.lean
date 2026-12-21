import Q473HilbertBranchFieldDimensions
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

noncomputable def hilbertScalarAt473 {K : Type} [Field K] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of K)) (y : Y) : K →+* (Y.presheaf.stalk y) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫
    (Spec (.of K)).presheaf.germ ⊤ (p y) (by trivial) ≫ p.stalkMap y).hom

noncomputable def hilbertStalkAt473 {B Y : Scheme.{0}} (f : B ⟶ Y)
    (b : B) (y : Y) (h : f b = y) :
    (Y.presheaf.stalk y) →+* (B.presheaf.stalk b) := by
  subst y
  exact (f.stalkMap b).hom

theorem hilbertStalkAt_scalar473 {K : Type} [Field K] {B Y : Scheme.{0}}
    (f : B ⟶ Y) (p : Y ⟶ Spec (.of K)) (b : B) (y : Y) (h : f b = y) (a : K) :
    hilbertStalkAt473 f b y h (hilbertScalarAt473 p y a) =
      hilbertScalarAt473 (f ≫ p) b a := by
  subst y
  unfold hilbertScalarAt473
  rw [Scheme.Hom.stalkMap_comp]
  rfl

noncomputable abbrev hilbertStructureAlgebra473 {K : Type} [Field K]
    {Y : Scheme.{0}} [IsIntegral Y] (p : Y ⟶ Spec (.of K)) :
    Algebra K Y.functionField :=
  (hilbertScalarAt473 p (genericPoint Y)).toAlgebra

noncomputable def hilbertStructureEmbedding473 {K : Type} [Field K]
    {B Y : Scheme.{0}} [IsIntegral B] [IsIntegral Y]
    (f : B ⟶ Y) (p : Y ⟶ Spec (.of K)) (q : B ⟶ Spec (.of K))
    (baseEq : f ≫ p = q) (hit : f (genericPoint B) = genericPoint Y) :
    letI := hilbertStructureAlgebra473 p
    letI := hilbertStructureAlgebra473 q
    Y.functionField →ₐ[K] B.functionField := by
  subst q
  letI := hilbertStructureAlgebra473 p
  letI := hilbertStructureAlgebra473 (f ≫ p)
  exact { toRingHom := hilbertStalkAt473 f (genericPoint B) (genericPoint Y) hit
          commutes' := hilbertStalkAt_scalar473 f p (genericPoint B) (genericPoint Y) hit }
end Q473Plus.Effect.Payload
