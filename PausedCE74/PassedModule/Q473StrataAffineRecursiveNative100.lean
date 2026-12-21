import Q473StrataRecursiveRootNative100
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem affineRecursiveNative100 {R A L O : Type}
    [CommRing R] [CommRing A] [Field L]
    (j : R →+* A) (f : R →+* L)
    (y : O → (Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of A)))
    (hy : ∀ a, y a ≫ Spec.map (CommRingCat.ofHom j) = Spec.map (CommRingCat.ofHom f))
    (p : Polynomial R) (hp : p.Monic) (z : A) (hz : p.eval₂ j z = 0)
    (ds : List ℕ) (n : ℕ)
    (hf : ∀ t, (p.map f).IsRoot t → recursiveRootNative100 n ds
      {a : O // (Spec.preimage (y a)).hom z = t}) :
    recursiveRootNative100 n (p.natDegree :: ds) O := by
  rw [recursiveRootNative100]
  exact ⟨L, inferInstance, p.map f, fun a => (Spec.preimage (y a)).hom z,
    (hp.map f).ne_zero, Polynomial.natDegree_map_le,
    fun a => regularRootNative94 j f _ (affineCompatNative95 j f (y a) (hy a)) p z hz, hf⟩
#print axioms affineRecursiveNative100
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
