import Q473StrataTreeN
import Q473StrataReviewR
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem smoothAtGenericPullbackImage {X B : Scheme.{0}} [IsIntegral B]
    (p : X ⟶ B) [LocallyOfFinitePresentation p]
    (x : ↥(pullback p (B.fromSpecStalk (genericPoint B))))
    (hx : x ∈ (pullback.snd p (B.fromSpecStalk (genericPoint B))).smoothLocus) :
    pullback.fst p (B.fromSpecStalk (genericPoint B)) x ∈ p.smoothLocus := by
  let b := B.fromSpecStalk (genericPoint B)
  letI : Flat b := flatGenericSpec B
  have hb : Function.Bijective (b.stalkMap (pullback.snd p b x)).hom :=
    ⟨flatStalkInjective b _, b.stalkMap_surjective _⟩
  have hc : ((pullback.fst p b ≫ p).stalkMap x).hom.FormallySmooth := by
    rw [pullback.condition, Scheme.Hom.stalkMap_comp]
    exact (RingHom.FormallySmooth.of_bijective hb).comp
      (Scheme.Hom.mem_smoothLocus.mp hx)
  rw [Scheme.Hom.stalkMap_comp] at hc
  exact Scheme.Hom.mem_smoothLocus.mpr
    (formallySmoothCancelTarget _ _ (genericPullbackStalkBijective p x) hc)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
