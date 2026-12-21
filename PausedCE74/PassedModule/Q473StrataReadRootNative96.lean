import Q473StrataAffineRootNative95
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem readAffineNative96 {A L : Type} [CommRing A] [Field L]
    (x : A →+* L) :
    (Spec.preimage (Spec.map (CommRingCat.ofHom x))).hom = x := by
  have e : Spec.preimage (Spec.map (CommRingCat.ofHom x)) = CommRingCat.ofHom x := by
    apply Spec.map_injective
    rw [Spec.map_preimage]
  rw [e]
  rfl

theorem readRootNative96 {R A L : Type} [CommRing R] [CommRing A] [Field L]
    (j : R →+* A) (f : R →+* L)
    (y : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of A))
    (hy : y ≫ Spec.map (CommRingCat.ofHom j) = Spec.map (CommRingCat.ofHom f))
    (p : Polynomial R) (z : A) (hz : p.eval₂ j z = 0) :
    ∃ g : AdjoinRoot p →+* L, g (AdjoinRoot.root p) = (Spec.preimage y).hom z ∧
      ∀ a, g (AdjoinRoot.of p a) = f a := by
  have h := regularRootNative94 j f (Spec.preimage y).hom (affineCompatNative95 j f y hy) p z hz
  have he : p.eval₂ f ((Spec.preimage y).hom z) = 0 := by
    rw [← Polynomial.eval_map]
    exact h
  exact ⟨AdjoinRoot.lift f _ he, by simp, fun a => by simp⟩

theorem readRootUniqueNative96 {R L : Type*} [CommRing R] [Field L]
    {p : Polynomial R} (g h : AdjoinRoot p →+* L)
    (hr : g (AdjoinRoot.root p) = h (AdjoinRoot.root p))
    (hc : ∀ a, g (AdjoinRoot.of p a) = h (AdjoinRoot.of p a)) : g = h := by
  apply RingHom.ext
  intro b
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective b
  induction q using Polynomial.induction_on' with
  | add q r hq hr' => rw [map_add, map_add, map_add, hq, hr']
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
    change g (AdjoinRoot.of p a) * g (AdjoinRoot.root p) ^ n =
      h (AdjoinRoot.of p a) * h (AdjoinRoot.root p) ^ n
    rw [hc,hr]
#print axioms readRootNative96
#print axioms readRootUniqueNative96
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
