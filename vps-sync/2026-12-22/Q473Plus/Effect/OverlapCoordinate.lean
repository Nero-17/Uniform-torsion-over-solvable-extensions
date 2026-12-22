import Q473Plus.Effect.OverlapWedge
namespace Q473Plus.Effect.Payload
open Module KaehlerDifferential
open scoped nonZeroDivisors

theorem overlapCoordinate {k : Type} [Field k] {R : Type} [CommRing R]
    (K : Type) [Field K] [Algebra k R] [Algebra k K] [Algebra R K]
    [IsScalarTower k R K] [IsFractionRing R K] {r : ℕ}
    (b : Basis (Fin r) R (KaehlerDifferential k R)) (j : Fin r) (x : R) :
    ∃ y : R, algebraMap R K y =
      (overlapBasis K (nonZeroDivisors R) b).coord j (D k K (algebraMap R K x)) := by
  refine ⟨b.coord j (D k R x), ?_⟩
  rw [← KaehlerDifferential.map_D k k R K]
  simp [Basis.coord_apply, overlapBasis, -KaehlerDifferential.map_D]

end Q473Plus.Effect.Payload


