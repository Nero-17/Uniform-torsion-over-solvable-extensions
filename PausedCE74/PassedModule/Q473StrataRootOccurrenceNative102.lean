import Q473StrataRootFibreNative97
import Q473StrataCountTicketNative101
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem rootOccurrenceNative102 {R A L O T : Type*}
    [CommRing R] [CommRing A] [Field L] (j : R →+* A) (f : R →+* L)
    (p : Polynomial R) (z : A) (hz : p.eval₂ j z = 0) (hp : p.Monic)
    (x : O → A →+* L) (hx : ∀ a, (x a).comp j = f)
    (occurs : ℕ → Prop) (bound : T → ℕ) (t : T)
    (checked : ∀ k, occurs k → k ≤ bound t)
    (realized : ∀ g : AdjoinRoot p →+* L, (∀ a, g (AdjoinRoot.of p a) = f a) →
      ∀ k, (Fin k ↪ {a : O // (x a).comp (AdjoinRoot.lift j z hz) = g}) → occurs k) :
    Finite O ∧ Nat.card O ≤ p.natDegree * bound t := by
  apply rootFibreBoundNative97 j f p z hz x hx hp (bound t)
  intro g hg
  exact countTicketNative101 occurs bound t checked (realized g hg)
#print axioms rootOccurrenceNative102
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

