import Q473HilbertOverlapBase
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X : Scheme.{0}} (U : X.OpenCover.{0})
    (i j : U.I₀) {T : Scheme.{0}} (a : T ⟶ U.X i) (b : T ⟶ U.X j)

theorem hilbertChartLiftUnique473 (h : a ≫ U.f i = b ≫ U.f j) :
    ∃! t : T ⟶ pullback (U.f i) (U.f j),
      t ≫ pullback.fst _ _ = a ∧ t ≫ pullback.snd _ _ = b := by
  refine ⟨pullback.lift a b h, ⟨pullback.lift_fst a b h, pullback.lift_snd a b h⟩, ?_⟩
  intro t ht
  apply pullback.hom_ext
  · exact ht.1.trans (pullback.lift_fst a b h).symm
  · exact ht.2.trans (pullback.lift_snd a b h).symm

end Q473Plus.Effect.Payload
