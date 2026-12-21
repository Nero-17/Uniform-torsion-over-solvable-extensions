import Q473StrataTowerBoundNative99
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem readRootExtensionNative100 {R L E : Type*}
    [CommRing R] [Field L] [Field E] {p : Polynomial R}
    (g : AdjoinRoot p →+* L) (e : L →+* E)
    (h : AdjoinRoot p →+* E)
    (hr : h (AdjoinRoot.root p) = e (g (AdjoinRoot.root p)))
    (hc : ∀ a, h (AdjoinRoot.of p a) = e (g (AdjoinRoot.of p a))) :
    h = e.comp g ∧
      ∀ g' : AdjoinRoot p →+* L, e.comp g = e.comp g' → g = g' := by
  refine ⟨readRootUniqueNative96 h (e.comp g) hr hc, ?_⟩
  intro g' he
  exact reflectAffineNative98 e he
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
