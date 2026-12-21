import Q473StrataSelectorLiftNative95
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem affineCompatNative95 {R A L : Type} [CommRing R] [CommRing A] [Field L]
    (j : R →+* A) (f : R →+* L)
    (y : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of A))
    (hy : y ≫ Spec.map (CommRingCat.ofHom j) = Spec.map (CommRingCat.ofHom f)) :
    (Spec.preimage y).hom.comp j = f := by
  have e : CommRingCat.ofHom j ≫ Spec.preimage y = CommRingCat.ofHom f := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, hy]
  exact congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of L => g.hom) e

theorem affineRootBoundNative95 {O R A L : Type} [CommRing R] [CommRing A] [Field L]
    (j : R →+* A) (f : R →+* L)
    (y : O → (Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of A)))
    (hy : ∀ a, y a ≫ Spec.map (CommRingCat.ofHom j) = Spec.map (CommRingCat.ofHom f))
    (p : Polynomial R) (hp : p.Monic) (z : A) (hz : p.eval₂ j z = 0)
    (D : L → Type*) (lift : ∀ a, D ((Spec.preimage (y a)).hom z))
    (back : ∀ t, D t → O)
    (sect : ∀ a, back ((Spec.preimage (y a)).hom z) (lift a) = a)
    (n : ℕ) (fib : ∀ t, (p.map f).IsRoot t →
      Finite (D t) ∧ Nat.card (D t) ≤ n) :
    Finite O ∧ Nat.card O ≤ p.natDegree * n := by
  exact regularSelectorLiftBoundNative95 j f (fun a => (Spec.preimage (y a)).hom)
    (fun a => affineCompatNative95 j f (y a) (hy a)) p hp z hz D lift back sect n fib
#print axioms affineRootBoundNative95
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
