import Q473HilbertOverlapAffineLift
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X : Scheme.{0}} (U : X.OpenCover.{0})
    (i j : U.I₀) {T : Scheme.{0}} (a : T ⟶ U.X i) (b : T ⟶ U.X j)

theorem hilbertChartLiftBaseChange473 (h : a ≫ U.f i = b ≫ U.f j)
    {T' : Scheme.{0}} (v : T' ⟶ T) :
    ∃! t : T' ⟶ pullback (U.f i) (U.f j),
      t ≫ pullback.fst _ _ = v ≫ a ∧ t ≫ pullback.snd _ _ = v ≫ b := by
  apply hilbertChartLiftUnique473 U i j (v ≫ a) (v ≫ b)
  rw [Category.assoc, Category.assoc, h]

end Q473Plus.Effect.Payload
