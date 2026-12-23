import Mathlib

namespace Q473.CE74

theorem period_free_transport
    {H L : Type*} [AddCommGroup H] [AddCommGroup L]
    (R : Type*) [Ring R] [Module R L] {g : ℕ}
    (e : H ≃ₗ[ℤ] L) (b : Module.Basis (Fin (2 * g)) ℤ L) :
    ∃ c : Module.Basis (Fin (2 * g)) ℤ H,
      (∀ i, e (c i) = b i) ∧
      (∀ h i, c.repr h i = b.repr (e h) i) ∧
      Module.Finite ℤ H ∧ Module.Free ℤ H ∧
      ∃ ρ : R →+* Module.End ℤ H, ∀ r h, e (ρ r h) = r • e h := by
  let c := b.map e.symm
  let a : R →+* Module.End ℤ L := Module.toModuleEnd ℤ L
  let ρ : R →+* Module.End ℤ H := e.symm.conjRingEquiv.toRingHom.comp a
  refine ⟨c, ?_, ?_, Module.Finite.of_basis c, Module.Free.of_basis c, ρ, ?_⟩
  · intro i
    exact e.apply_symm_apply (b i)
  · intro h i
    rfl
  · intro r h
    exact e.apply_symm_apply (r • e h)

end Q473.CE74
