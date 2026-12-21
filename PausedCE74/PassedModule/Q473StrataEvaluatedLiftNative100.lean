import Q473StrataTowerBoundNative99
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem adjoinRootEvaluationNative100
    {R A L : Type*} [CommRing R] [CommRing A] [CommRing L]
    (j : R →+* A) (x : A →+* L)
    (p : Polynomial R) (z : A) (hz : p.eval₂ j z = 0) :
    ∃ g : AdjoinRoot p →+* L, g (AdjoinRoot.root p) = x z ∧
      ∀ r : R, g (AdjoinRoot.of p r) = x (j r) := by
  exact ⟨x.comp (AdjoinRoot.lift j z hz), by simp, fun r => by simp⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
