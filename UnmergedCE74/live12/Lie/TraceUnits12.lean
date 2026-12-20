import RankBasis08
import Q473.ModelBridge.Coordinates
import TraceMarked04
import Coker
import Q473Plus.Lie.Multiplicity
import Q473Plus.Lie.FrameDenom
import Q473Plus.Lie.OrderAction
import Q473Plus.Lie.NearbyForbid
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.ModelBridge

theorem traceUnits12 {d : ℕ} {B F R H₀ : Type} [Field F] [Ring R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [AddCommGroup H₀]
    {m D : B → ℕ} (e : (Σ l, Fin (m l) × Fin (D l)) ≃ Fin d)
    (ρ : R →+* Module.End ℤ H₀) (base : H₀ ≃ₗ[ℤ] (Fin d → ℤ))
    (P Q : Matrix (Fin d) (Fin d) F)
    (h : ∀ l k, blockUnit e F l k k ∈ Submodule.span F (Set.range (fun j =>
      P * (matrixAction ρ base (Module.finBasis ℤ R j)).map (Int.castRingHom F) * Q))) :
    ∃ coeff : ∀ l, Fin (D l) → Fin (Module.finrank ℤ R) → F,
      ∀ l k, blockUnit e F l k k =
        P * (∑ j, coeff l k j • (matrixAction ρ base (Module.finBasis ℤ R j)).map
          (Int.castRingHom F)) * Q := by
  classical
  have expand (l : B) (k : Fin (D l)) := Submodule.mem_span_range_iff_exists_fun.mp (h l k)
  choose coeff hc using expand
  refine ⟨coeff, ?_⟩
  intro l k
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact (hc l k).symm

end Q473Plus.Lie.Nearby
