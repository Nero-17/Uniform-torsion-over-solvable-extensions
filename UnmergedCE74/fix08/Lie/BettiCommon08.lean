import CommonOver06
import IntegralSpan06
import Q473.Limit.IsogenyInput
import Q473Plus.Effect.CatalogCorners

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Primes Matrix

theorem betti_common_span08 {F R H : Type} [Field F] [CharZero F]
    [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R] [AddCommGroup H] {n : ℕ}
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (Fin n → ℤ))
    (E : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (geom : ∀ s, (Int.castRingHom ℂ).mapMatrix
      (matrixAction ρ b (Module.finBasis ℤ R s)) ∈ E) :
    ∃ (L : Type) (_ : Field L) (f : ℂ →+* L) (j : F →+* L),
      Function.Injective j ∧
      ∀ x ∈ Submodule.span F ((Int.castRingHom F).mapMatrix ''
        Set.range (fun s => matrixAction ρ b (Module.finBasis ℤ R s))),
        j.mapMatrix x ∈ Submodule.span L (f.mapMatrix '' (E : Set _)) := by
  obtain ⟨L, inst, f, j, _, hj, _⟩ := commonComplexOver06 F
  letI : Field L := inst
  refine ⟨L, inst, f, j, hj, ?_⟩
  intro x hx
  refine integral_span_transfer06 j f _ E ?_ x hx
  rintro A ⟨s, rfl⟩
  exact geom s

end Q473Plus.Effect.RankTables
