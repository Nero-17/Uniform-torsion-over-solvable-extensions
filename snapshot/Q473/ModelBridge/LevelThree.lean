import Q473.ModelBridge.EndOrder
import Q473.Rank.Lattice

/-! Detecting the kernel of a finite action on the geometric endomorphism
lattice by its action on the quotient by three. -/
namespace Q473.ModelBridge

open Q473.Polar Q473.PolarBridge Q473.Rank

variable {R : Type} [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R]
  {G : Type*} [Group G] (ρ : G →* (R ≃ₗ[ℤ] R)) [Finite ρ.range]

/-- A group element acting as the identity modulo three fixes every
endomorphism in the integral lattice. -/
theorem end_action_trivial_of_level_three (σ : G)
    (hσ : ∀ x : R, ∃ y : R, ρ σ x - x = (3 : ℕ) • y) : ρ σ = 1 := by
  classical
  letI : Fintype ρ.range := Fintype.ofFinite ρ.range
  letI : DistribMulAction ρ.range R :=
    { smul := fun a x => a.val x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun a => map_zero a.val
      smul_add := fun a x y => map_add a.val x y }
  let e := (Module.finBasis ℤ R).equivFun.toAddEquiv
  let a : ρ.range := ⟨ρ σ, σ, rfl⟩
  apply LinearEquiv.ext
  exact level_three_rigidity (integralNormSq ρ.range e)
    (integralNormSq_zero ρ.range e) (integralNormSq_parallelogram ρ.range e)
    (ρ σ).toAddEquiv.toAddMonoidHom (integralNormSq_invariant ρ.range e a) hσ

/-- The same criterion in terms of the induced map on the actual quotient. -/
theorem end_action_trivial_of_quotient_three (σ : G)
    (hσ : torsionReduction 3 (ρ σ).toLinearMap = LinearMap.id) : ρ σ = 1 := by
  apply end_action_trivial_of_level_three ρ σ
  intro x
  have hx := LinearMap.congr_fun hσ ((multipleLattice ℤ R 3).mkQ x)
  rw [torsionReduction_mk, LinearMap.id_apply] at hx
  have hz : (multipleLattice ℤ R 3).mkQ (ρ σ x - x) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hx
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_multipleLattice_iff] at hz
  obtain ⟨y, hy⟩ := hz
  exact ⟨y, hy.symm⟩

end Q473.ModelBridge
