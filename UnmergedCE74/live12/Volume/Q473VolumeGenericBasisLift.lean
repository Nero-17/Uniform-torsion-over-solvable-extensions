import Q473VolumeSheetIndexedBasis
open Module
namespace Q473Plus.Cad

theorem volume_generic_basis_lift {K F A H R : Type}
    [Field K] [Field F] [Algebra ℂ K] [Algebra ℂ F] [Algebra K F] [IsScalarTower ℂ K F]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup R] [Module ℂ R]
    (generic : A →ₗ[ℂ] F) (hg : Function.Injective generic)
    (base : H →ₗ[ℂ] K) (t : H →ₗ[ℂ] R)
    {D : Type} (basis : D → F)
    (regular : ∀ i, ∀ u : LinearMap.ker t, base u.val • basis i ∈ LinearMap.range generic) :
    ∃ lift : D → (LinearMap.ker t) →ₗ[ℂ] A,
      ∀ i u, generic (lift i u) = base u.val • basis i := by
  classical
  let mult (i : D) : (LinearMap.ker t) →ₗ[ℂ] F :=
    { toFun := fun u => base u.val • basis i
      map_add' := by
        intro u v
        simp only [Submodule.coe_add, map_add, add_smul]
      map_smul' := by
        intro c u
        change base (c • u.val) • basis i = c • (base u.val • basis i)
        rw [map_smul, smul_assoc] }
  let toRange (i : D) : (LinearMap.ker t) →ₗ[ℂ] LinearMap.range generic :=
    (mult i).codRestrict (LinearMap.range generic) (regular i)
  let equiv := LinearEquiv.ofInjective generic hg
  refine ⟨fun i => equiv.symm.toLinearMap.comp (toRange i), ?_⟩
  intro i u
  exact congrArg Subtype.val (equiv.apply_symm_apply (toRange i u))

#print axioms volume_generic_basis_lift
end Q473Plus.Cad

