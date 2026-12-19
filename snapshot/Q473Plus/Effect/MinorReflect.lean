import Q473Plus.Effect.WedgeCompound
namespace Q473Plus.Effect.Payload
open Matrix
variable {R F : Type} [CommRing R] [CommRing F] {n m k : ℕ}

theorem minor_projector_reflect (P : Matrix (Fin n) (Fin n) R)
    (σ : Fin k → Fin m → Fin n) (f : R →+* F) (hf : Function.Injective f)
    (h : LineProjector (minorProjector (P.map f) σ)) : LineProjector (minorProjector P σ) := by
  have e (i j : Fin k) : f (minorProjector P σ i j) = minorProjector (P.map f) σ i j := by
    simp only [minorProjector, Matrix.of_apply, RingHom.map_det]
    rfl
  constructor
  · apply hf
    rw [map_sum,map_one]
    simp only [e]
    exact h.trace
  · intro i j a b
    apply hf
    rw [map_mul,map_mul,e,e,e,e]
    exact h.minors i j a b
end Q473Plus.Effect.Payload

