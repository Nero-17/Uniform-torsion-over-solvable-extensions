import Mathlib

namespace Q473.CE74.FiniteEndRank

open Module

/-- A faithful integral action supplies the basis for basiswise descent. -/
theorem basis_of_action {E L : Type*} [Ring E] [AddCommGroup L] {g : ℕ}
    (basis : Module.Basis (Fin (2 * g)) ℤ L)
    (action : E →+* Module.End ℤ L) (faithful : Function.Injective action) :
    Module.Finite ℤ E ∧ Module.Free ℤ E ∧
      ∃ r : ℕ, Nonempty (Module.Basis (Fin r) ℤ E) ∧ r ≤ 4 * g ^ 2 := by
  letI : Module.Free ℤ L := Module.Free.of_basis basis
  letI : Module.Finite ℤ L := Module.Finite.of_basis basis
  let f : E →ₗ[ℤ] (L →ₗ[ℤ] L) := action.toAddMonoidHom.toIntLinearMap
  have hf : Function.Injective f := faithful
  letI : Module.Finite ℤ E := Module.Finite.of_injective f hf
  letI : Module.Finite ℤ (LinearMap.range f) :=
    Module.Finite.of_injective (LinearMap.range f).subtype (LinearMap.range f).subtype_injective
  letI : Module.Free ℤ E :=
    Module.Free.of_equiv (LinearEquiv.ofInjective f hf).symm
  refine ⟨inferInstance, inferInstance, finrank ℤ E, ⟨Module.finBasis ℤ E⟩, ?_⟩
  have hL : finrank ℤ L = 2 * g := by
    rw [finrank_eq_card_basis basis, Fintype.card_fin]
  calc
    finrank ℤ E ≤ finrank ℤ (L →ₗ[ℤ] L) := LinearMap.finrank_le_finrank_of_injective hf
    _ = finrank ℤ L * finrank ℤ L := Module.finrank_linearMap ℤ ℤ L L
    _ = 4 * g ^ 2 := by rw [hL]; ring

end Q473.CE74.FiniteEndRank
