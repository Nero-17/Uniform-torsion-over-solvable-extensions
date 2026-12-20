import Mathlib

namespace Q473Plus.Cad

open LinearMap

/-- On the kernel of the restriction to the pole divisor, multiplication
by each generic basis element lands in every regular chart. -/
theorem liftOfPoleCharts
    {K F H R A I D : Type} [Field K] [Field F] [Algebra ℂ K]
    [Algebra K F] [Algebra ℂ F] [IsScalarTower ℂ K F]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup R] [Module ℂ R]
    [AddCommGroup A] [Module ℂ A]
    (base : H →ₗ[ℂ] K) (t : H →ₗ[ℂ] R) (generic : A →ₗ[ℂ] F)
    (hg : Function.Injective generic) (b : D → F)
    (regular : I → Subalgebra ℂ F) (frame pole : I → F)
    (nonzero : ∀ j, pole j ≠ 0)
    (glue : ∀ z : F, (∀ j, frame j * z ∈ regular j) → z ∈ LinearMap.range generic)
    (basis : ∀ i j, pole j * b i ∈ regular j)
    (vanish : ∀ u : LinearMap.ker t, ∀ j,
      (frame j * algebraMap K F (base u.val)) / pole j ∈ regular j) :
    ∃ lift : D → (LinearMap.ker t →ₗ[ℂ] A),
      ∀ i u, generic (lift i u) = base u.val • b i := by
  let prod (i : D) : LinearMap.ker t →ₗ[ℂ] F :=
    { toFun := fun u => base u.val • b i
      map_add' := by
        intro u v
        simp only [Submodule.coe_add, map_add, add_smul]
      map_smul' := by
        intro c u
        change base (c • u.val) • b i = c • (base u.val • b i)
        rw [map_smul, smul_assoc] }
  have lands (i : D) (u : LinearMap.ker t) : prod i u ∈ LinearMap.range generic := by
    apply glue
    intro j
    change frame j * (base u.val • b i) ∈ regular j
    rw [Algebra.smul_def]
    have h := (regular j).mul_mem (vanish u j) (basis i j)
    rw [← mul_assoc, div_mul_cancel₀ _ (nonzero j), mul_assoc] at h
    exact h
  let e := LinearEquiv.ofInjective generic hg
  refine ⟨fun i => e.symm.toLinearMap.comp ((prod i).codRestrict _ (lands i)), ?_⟩
  intro i u
  exact congrArg Subtype.val (e.apply_symm_apply ((prod i).codRestrict _ (lands i) u))

end Q473Plus.Cad
