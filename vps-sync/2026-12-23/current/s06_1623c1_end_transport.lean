import Mathlib

namespace Q473.CE74.EndTransport1623

theorem transport {R M N H L : Type*} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [Module Rᵐᵒᵖ M] [Module Rᵐᵒᵖ N]
    [AddCommGroup H] [AddCommGroup L]
    (u : M ≃ₗ[Rᵐᵒᵖ] N) (v : H ≃ₗ[ℤ] L)
    (ρ : Module.End Rᵐᵒᵖ M →+* Module.End ℤ H) :
    ∃ (C : Module.End Rᵐᵒᵖ M ≃+* Module.End Rᵐᵒᵖ N)
      (σ : Module.End Rᵐᵒᵖ N →+* Module.End ℤ L),
      (∀ f x, σ (C f) (v x) = v (ρ f x)) ∧
      (∀ f m, C f (u m) = u (f m)) := by
  let C : Module.End Rᵐᵒᵖ M ≃+* Module.End Rᵐᵒᵖ N := u.conjRingEquiv
  let σ := v.conjRingEquiv.toRingHom.comp (ρ.comp C.symm.toRingHom)
  refine ⟨C, σ, ?_, ?_⟩
  · intro f x
    change v (ρ (C.symm (C f)) (v.symm (v x))) = v (ρ f x)
    rw [C.symm_apply_apply, v.symm_apply_apply]
  · intro f m
    change u (f (u.symm (u m))) = u (f m)
    rw [u.symm_apply_apply]

end Q473.CE74.EndTransport1623
