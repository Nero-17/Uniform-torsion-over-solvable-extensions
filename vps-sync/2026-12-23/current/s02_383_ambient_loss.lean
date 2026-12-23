import s02_383_atom_filtration
import s02_383_basis_loss
import s02_383_atom_term

namespace Q473Plus.Exact.AtomFiltration383
open Module

variable {p : ℕ} [Fact p.Prime] {A W R : Type*}
    [LieRing A] [LieAlgebra ℚ_[p] A] [LieAlgebra.IsSemisimple ℚ_[p] A]
    [Fintype (SimpleIndex ℚ_[p] A)] [Fintype R]
    [NormedRing W] [NormedAlgebra ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
    {S : Submodule ℚ_[p] W} (E : A ≃ₗ[ℚ_[p]] S) (b : Basis R ℚ_[p] S)

private noncomputable def transported383 : S →ₗ[ℚ_[p]] S →ₗ[ℚ_[p]] S :=
  LinearMap.mk₂ ℚ_[p] (fun x y : S => E ⁅E.symm x, E.symm y⁆)
    (by intros; rw [map_add, add_lie, map_add])
    (by intros; rw [map_smul, smul_lie, map_smul])
    (by intros; rw [map_add, lie_add, map_add])
    (by intros; rw [map_smul, lie_smul, map_smul])

theorem ambient_loss
    (rep : ∀ x y : A, (E x : W) * (E y : W) - (E y : W) * (E x : W) =
      (E ⁅x,y⁆ : W)) :
    ∃ c : ℕ, ∀ (i : SimpleIndex ℚ_[p] A) (r s : ℤ) (u v : W),
      u ∈ F E b i r → v ∈ F E b i s →
      u * v - v * u ∈ F E b i (r + s - (c : ℤ)) := by
  obtain ⟨c, hc⟩ := Q473.BasisLoss383.basis_loss b (transported383 E)
  refine ⟨c, ?_⟩
  rintro i r s _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  have he := rep (E.symm x) (E.symm y)
  rw [E.apply_symm_apply, E.apply_symm_apply] at he
  rw [he, mem_iff]
  intro j
  have h := hc r s (E (atomProj i (E.symm x))) (E (atomProj i (E.symm y))) hx hy j
  change ‖b.coord j (E ⁅E.symm (E (atomProj i (E.symm x))),
    E.symm (E (atomProj i (E.symm y)))⁆)‖ ≤ _ at h
  rw [E.symm_apply_apply, E.symm_apply_apply] at h
  change ‖b.coord j (E (atomProj i (E.symm (E ⁅E.symm x, E.symm y⁆))))‖ ≤ _
  rw [E.symm_apply_apply, atomProj_bracket383]
  exact h

end Q473Plus.Exact.AtomFiltration383
