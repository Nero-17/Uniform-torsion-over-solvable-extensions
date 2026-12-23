import Mathlib

namespace Q473.CE74

theorem s08_2225_liealgclosed
    (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (L : Type*) [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    [LieAlgebra.IsSolvable L]
    (V : Type*) [AddCommGroup V] [Module K V] [Module.Finite K V]
    [LieRingModule L V] [LieModule K L V] [Nontrivial V] :
    ∃ (χ : Module.Dual K L) (w : V), w ≠ 0 ∧ ∀ x : L, ⁅x, w⁆ = χ x • w := by
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K L V
  letI : Nontrivial (LieModule.weightSpace V χ) := hχ
  obtain ⟨w, hw⟩ := exists_ne (0 : LieModule.weightSpace V χ)
  refine ⟨χ, w.val, fun h => hw (Subtype.ext h), ?_⟩
  exact (LieModule.mem_weightSpace χ w.val).mp w.property

end Q473.CE74
