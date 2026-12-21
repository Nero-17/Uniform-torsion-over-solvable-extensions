import Q473StrataRecursiveRootNative100
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem rootPrefixNative104 {O R A L : Type}
    [CommRing R] [CommRing A] [Field L]
    (j : R →+* A) (f : R →+* L) (x : O → A →+* L)
    (hx : ∀ a, (x a).comp j = f)
    (p : Polynomial R) (hp : p.Monic)
    (z : A) (hz : p.eval₂ j z = 0)
    (ds : List ℕ) (n : ℕ)
    (hf : ∀ t, (p.map f).IsRoot t →
      recursiveRootNative100 n ds {a : O // x a z = t}) :
    recursiveRootNative100 n (p.natDegree :: ds) O := by
  rw [recursiveRootNative100]
  refine ⟨L, inferInstance, p.map f, fun a => x a z,
    (hp.map f).ne_zero, Polynomial.natDegree_map_le, ?_, hf⟩
  intro a
  exact regularRootNative94 j f (x a) (hx a) p z hz
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
