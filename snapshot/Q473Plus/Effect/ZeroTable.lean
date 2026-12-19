import Q473Plus.Effect.GroundRank
import Q473Plus.Effect.FourthTables
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety CornerTransport
theorem zero_table (comparison : IntegralComparison) {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : A.dim = 0) (H J : ℕ) :
    ∃ D : Coordinates (1 : groundOrder A) 0, regularCoefficients D ∈ computedCatalog H J 0 := by
  obtain ⟨free,finite,bound⟩ := ground_free_rank comparison A
  rw [h] at bound
  have hr : Module.finrank ℤ ↥(groundOrder A) = 0 := by omega
  have sub : Subsingleton ↥(groundOrder A) := by
    let B := Module.finBasis ℤ ↥(groundOrder A)
    constructor
    intro x y
    apply B.repr.injective
    ext i
    exact (Nat.not_lt_zero i.val (hr ▸ i.isLt)).elim
  apply computed_cover (fun _ : Fin 0 => (0 : groundOrder A)) 0
    (fun _ _ _ => Subsingleton.elim _ _) H J
  · simp
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
end Q473Plus.Effect.RankTables
