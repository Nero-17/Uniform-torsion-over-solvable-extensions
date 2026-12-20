import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.PullbackCarrier

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {U V X : Scheme.{0}} (f : U ⟶ X) (g : V ⟶ X)
    [IsOpenImmersion f] [IsDominant g]

theorem hilbertDenseFst : IsDominant (pullback.fst f g) := by
  rw [isDominant_iff, DenseRange, Scheme.Pullback.range_fst]
  exact (show Dense (Set.range g) from g.denseRange).preimage f.isOpenEmbedding.isOpenMap

theorem hilbertDenseIntersection [IsDominant f] :
    IsDominant (pullback.fst f g ≫ f) := by
  letI := hilbertDenseFst f g
  infer_instance

theorem hilbertDenseChart [IsDominant f] {T : Scheme.{0}} (i : T ≅ pullback f g) :
    IsDominant (i.hom ≫ pullback.fst f g ≫ f) := by
  letI := hilbertDenseIntersection f g
  infer_instance

end Q473Plus.Effect.FiniteProof.Project19
