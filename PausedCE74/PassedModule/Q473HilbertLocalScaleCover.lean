import Q473HilbertLocalMarkedImage
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))

theorem hilbertLocalScaleCover473 {n : ℕ} (v : markedPoints p L → Fin n → L)
    (x : Fin n → L)
    (localHit : ∃ (i : U.I₀) (z : markedPoints (U.f i ≫ p) L) (a : L),
      a ≠ 0 ∧ x = a • v (hilbertLocalMarkedImage473 U p i z)) :
    ∃ (z : markedPoints p L) (a : L), a ≠ 0 ∧ x = a • v z := by
  obtain ⟨i, z, a, ha, hx⟩ := localHit
  exact ⟨hilbertLocalMarkedImage473 U p i z, a, ha, hx⟩

end Q473Plus.Effect.Payload
