import Mathlib
namespace Q473Plus.Lie.Nearby

theorem b04Kernel {R X Y : Type} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (π : X →ₗ[R] Y) (q : R) :
    let N := LinearMap.range (q • (LinearMap.id : Y →ₗ[R] Y))
    LinearMap.ker (N.mkQ.comp π) = N.comap π ∧
    ∀ v, N.mkQ (π v) = 0 ↔ ∃ y, π v = q • y := by
  intro N
  constructor
  · rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  · intro v
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    change (∃ y, q • y = π v) ↔ _
    exact exists_congr fun _ => eq_comm

end Q473Plus.Lie.Nearby
