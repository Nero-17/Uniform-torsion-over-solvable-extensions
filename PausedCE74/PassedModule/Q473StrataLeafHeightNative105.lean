import Q473StrataRecursiveRootNative100
import Q473StrataCountTicketNative101
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem leafHeightNative105 (O : Type) (T : Type*) (occurs : ℕ → Prop)
    (bound : T → ℕ) (t : T)
    (ht : ∀ k, occurs k → k ≤ bound t)
    (realized : ∀ k, (Fin k ↪ O) → occurs k) :
    recursiveRootNative100 (bound t) [] O := by
  rw [recursiveRootNative100]
  exact countTicketNative101 occurs bound t ht realized
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
