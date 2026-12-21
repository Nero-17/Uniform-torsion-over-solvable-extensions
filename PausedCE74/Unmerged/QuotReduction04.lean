import Mathlib

namespace Q473Plus.Lie.Nearby

/-- Use the canonical reduction on the target lattice, so its kernel
and the kernel on the source are witnessed by the same scalar. -/
theorem quotient_reduction_marked04 {R X Y : Type} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (π : X →ₗ[R] Y) (q : R) (v : X) (y : Y) (hv : π v = q • y) :
    let N := LinearMap.range (q • (LinearMap.id : Y →ₗ[R] Y))
    LinearMap.ker N.mkQ = N ∧
    LinearMap.ker (N.mkQ.comp π) = N.comap π ∧
    N.mkQ (π v) = 0 ∧
    ∀ x, x ∈ N.comap π ↔ ∃ z, π x = q • z := by
  intro N
  refine ⟨Submodule.ker_mkQ N, ?_, ?_, ?_⟩
  · rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  · rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨y, hv.symm⟩
  · intro x
    change (∃ z, q • z = π x) ↔ _
    exact exists_congr fun _ => eq_comm

end Q473Plus.Lie.Nearby
