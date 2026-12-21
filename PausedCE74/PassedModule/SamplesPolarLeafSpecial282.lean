import Mathlib
namespace Q473Plus.Effect.Payload

open Polynomial in
theorem polarLeafSpecial282 {K M : Type} [Field K] [Field M] [Algebra K M]
    {a : ℕ} (f : Fin a → Polynomial K) (nz : ∀ i, f i ≠ 0) :
    (∀ i, (f i).map (algebraMap K M) ≠ 0) ∧
    ∀ y : Fin a → K, (∀ i, (f i).eval (y i) = 0) →
      ∀ i, ((f i).map (algebraMap K M)).eval (algebraMap K M (y i)) = 0 := by
  constructor
  · intro i h
    apply nz i
    apply Polynomial.map_injective (algebraMap K M) (algebraMap K M).injective
    simpa using h
  · intro y hy i
    have he : (evalRingHom (algebraMap K M (y i))).comp (mapRingHom (algebraMap K M)) =
        (algebraMap K M).comp (evalRingHom (y i)) := by
      ext <;> simp
    have hv := DFunLike.congr_fun he (f i)
    simpa [hy i] using hv

#print axioms polarLeafSpecial282
end Q473Plus.Effect.Payload
