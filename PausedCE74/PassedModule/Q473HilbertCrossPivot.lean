import Q473HilbertPivotUnique
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open HilbertParameterCode
theorem embeddedCrossPivot473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (V : X.OpenCover.{0}) (a : U.I₀) (b : V.I₀)
    (z : Spec (.of L) ⟶ pullback (U.f a) (V.f b))
    (x y : markedPoints p L)
    (hx : x.val = (z ≫ pullback.fst (U.f a) (V.f b)) ≫ U.f a)
    (hy : y.val = (z ≫ pullback.snd (U.f a) (V.f b)) ≫ V.f b)
    (i j k : Fin D.1) (hi : w.v x i ≠ 0) (hj : w.v y j ≠ 0)
    (hk : w.v x k ≠ 0) :
    pivotPoint K k (HilbertParameterCode.PivotCompat473.pivotTransition k
      (HilbertParameterCode.PivotCompat473.pivotTransition i (w.v x))) =
    pivotPoint K k (HilbertParameterCode.PivotCompat473.pivotTransition k
      (HilbertParameterCode.PivotCompat473.pivotTransition j (w.v y))) := by
  have exy : x = y := by
    apply Subtype.ext
    rw [hx, hy, Category.assoc, Category.assoc, pullback.condition]
  subst y
  obtain ⟨_, h₁, h₂⟩ := embeddedCommonPivotUnique473 H u U p families r valid orbit D w
    x i j k (w.v x) (w.v x) (w.v x) (w.geom x i hi) (w.geom x j hj) (w.geom x k hk)
  exact h₁.trans h₂.symm
#print axioms embeddedCrossPivot473
end Q473Plus.Effect.Payload
