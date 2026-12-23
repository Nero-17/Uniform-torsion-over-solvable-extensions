import Mathlib

namespace Q473.ExpLine2228
open Matrix Filter

variable {K ι : Type*} [NontriviallyNormedField K] [Fintype ι] [DecidableEq ι]
variable (L : Submodule K (ι → K))

/-- The argument works for every subspace, in particular the common line. -/
def preserving : Submodule K (Matrix ι ι K) where
  carrier := {A | ∀ v ∈ L, A *ᵥ v ∈ L}
  zero_mem' := by
    intro v _
    rw [zero_mulVec]
    exact L.zero_mem
  add_mem' := by
    intro A B hA hB v hv
    rw [add_mulVec]
    exact L.add_mem (hA v hv) (hB v hv)
  smul_mem' := by
    intro c A hA v hv
    rw [smul_mulVec]
    exact L.smul_mem c (hA v hv)

variable {X : Matrix ι ι K}

theorem powers (stable : ∀ v ∈ L, X *ᵥ v ∈ L) (n : ℕ) :
    ∀ v ∈ L, (X ^ n) *ᵥ v ∈ L := by
  induction n with
  | zero =>
    intro v hv
    rwa [pow_zero, one_mulVec]
  | succ n ih =>
    intro v hv
    rw [pow_succ, ← mulVec_mulVec]
    exact ih _ (stable v hv)

theorem expTerm (stable : ∀ v ∈ L, X *ᵥ v ∈ L) (n : ℕ) :
    ∀ v ∈ L, ((n.factorial : K)⁻¹ • X ^ n) *ᵥ v ∈ L := by
  intro v hv
  rw [smul_mulVec]
  exact L.smul_mem _ (powers L stable n v hv)

theorem expSum [CompleteSpace K] (stable : ∀ v ∈ L, X *ᵥ v ∈ L)
    {E : Matrix ι ι K}
    (series : HasSum (fun n : ℕ => (n.factorial : K)⁻¹ • X ^ n) E) :
    ∀ v ∈ L, E *ᵥ v ∈ L := by
  change E ∈ preserving L
  apply (preserving L).isClosed_of_finiteDimensional.mem_of_tendsto series
  exact Eventually.of_forall fun s =>
    (preserving L).sum_mem fun n _ => expTerm L stable n

end Q473.ExpLine2228
