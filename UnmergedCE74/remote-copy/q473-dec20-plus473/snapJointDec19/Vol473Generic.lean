import Mathlib

open Module
namespace Q473Plus.Hilbert

/-- Compare sections in a rational frame of the pushforward with
the two twists of the line bundle downstairs. -/
theorem frame_bounds {K : Type} [Field K] [Algebra ℂ K]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {d : ℕ} (read : V →ₗ[ℂ] (Fin d → K)) (faithful : Function.Injective read)
    (L U : Submodule ℂ K) [FiniteDimensional ℂ L] [FiniteDimensional ℂ U]
    (extend : ∀ f : Fin d → K, (∀ j, f j ∈ L) → f ∈ LinearMap.range read)
    (bound : ∀ v j, read v j ∈ U) :
    d * finrank ℂ L ≤ finrank ℂ V ∧ finrank ℂ V ≤ d * finrank ℂ U := by
  let inc : (Fin d → L) →ₗ[ℂ] (Fin d → K) :=
    { toFun := fun f j => (f j).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective inc := by
    intro f g h
    exact funext fun j => Subtype.ext (congrFun h j)
  have hle : LinearMap.range inc ≤ LinearMap.range read := by
    rintro _ ⟨f,rfl⟩
    exact extend _ fun j => (f j).property
  let res : V →ₗ[ℂ] (Fin d → U) :=
    { toFun := fun v j => ⟨read v j, bound v j⟩
      map_add' := by
        intro v w
        ext j
        simp
      map_smul' := by
        intro c v
        ext j
        simp }
  have hr : Function.Injective res := by
    intro v w h
    exact faithful (funext fun j => congrArg Subtype.val (congrFun h j))
  constructor
  · have h := Submodule.finrank_mono hle
    rw [LinearMap.finrank_range_of_inj hi, LinearMap.finrank_range_of_inj faithful] at h
    simpa [Module.finrank_pi_fintype] using h
  · simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hr

end Q473Plus.Hilbert
