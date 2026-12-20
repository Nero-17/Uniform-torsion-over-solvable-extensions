import Q473Plus.Lie.MemberOrderData

namespace Q473Plus.Effect.Swap
open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473Plus.Lie.Primes Q473.Variety

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (ρ : ∀ i, MemberOrder i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))

/-- Section 6, rank exclusion over the coefficient field of the chosen model. -/
theorem tower_member_rank_exclusion (i : Member g d)
    (geom : PoincareData i.variety (fun a : MemberOrder i => matrixAction (ρ i) (b i) a))
    (K : Type) [Field K] [CharZero K]
    (y : Fin (Module.finrank ℤ (MemberOrder i)) → K) :
    ¬ Q473.Rank.hasRankOne (Q473.Rank.linComb (basisMatrices ρ b i) y) := by
  have reg : RegularGenerators (basisMatrices ρ b i) :=
    (geom.split.regular i.nonCM).reindex (Module.finBasis ℤ (MemberOrder i))
  exact Q473.Rank.no_rankOne_of_split_model (basisMatrices ρ b i)
    (fun L _ _ _ z => reg.hasRepeatedBlocks L z) K y

end Q473Plus.Effect.Swap
