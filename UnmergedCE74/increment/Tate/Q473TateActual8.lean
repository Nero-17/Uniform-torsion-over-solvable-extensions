import Q473TateDescent7

namespace Q473Plus.Cad.Fiber7
open Q473.ITateProd

variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Shifting by one level divides a compatible tower by three exactly
when the original level one vanishes. -/
theorem tower_kernel_three (x : tower R 3 M) :
    x.val 1 = 0 ↔ ∃ y : tower R 3 M, x = (3 : ℕ) • y := by
  constructor
  · intro hx
    let y : tower R 3 M :=
      ⟨fun n => x.val (n + 1), hx, fun n => x.property.2 (n + 1)⟩
    refine ⟨y, ?_⟩
    apply Subtype.ext
    funext n
    exact (x.property.2 n).symm
  · rintro ⟨y, rfl⟩
    exact (y.property.2 0).trans y.property.1

/-- The kernel statement on the inverse limit of the actual torsion kernels. -/
theorem levelOne_kernel_three (x : compatible 3 M) :
    (x.val 1).val = 0 ↔
      ∃ y : compatible 3 M, identify 3 R x = (3 : ℕ) • identify 3 R y := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := (tower_kernel_three R (identify 3 R x)).mp hx
    refine ⟨(identify 3 R (M := M)).symm z, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hz
  · rintro ⟨y, hy⟩
    exact (tower_kernel_three R (identify 3 R x)).mpr ⟨identify 3 R y, hy⟩

end Q473Plus.Cad.Fiber7
