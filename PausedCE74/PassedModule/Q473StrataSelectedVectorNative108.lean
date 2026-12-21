import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem selectedVectorNative108
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (t : K) (graph : (Fin 1 → Ω) → Prop)
    (h : ∀ y, graph y ↔ y 0 = algebraMap K Ω t) :
    (∃! y, graph y) ∧
      ∀ z : Fin 1 → K, graph (algebraMap K Ω ∘ z) →
        z = fun _ => t := by
  constructor
  · refine ⟨fun _ => algebraMap K Ω t, (h _).mpr rfl, ?_⟩
    intro y hy
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact (h y).mp hy
  · intro z hz
    have he : algebraMap K Ω (z 0) = algebraMap K Ω t := (h _).mp hz
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact (algebraMap K Ω).injective he
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
