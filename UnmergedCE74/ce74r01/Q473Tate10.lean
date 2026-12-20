import TowerPeriod26FIndex

namespace Q473Plus.Cad

variable {k K Ω G : Type*} [Field k] [Field K] [Field Ω] [Group G]
  [Algebra k K] [Algebra k Ω]

def tate10Fixing (i : K →ₐ[k] Ω) : Subgroup (Ω ≃ₐ[k] Ω) where
  carrier := {u | ∀ x : K, u (i x) = i x}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb x
    change a (b (i x)) = i x
    rw [hb x, ha x]
  inv_mem' := by
    intro a ha x
    change a.symm (i x) = i x
    apply a.injective
    rw [a.apply_symm_apply, ha x]

theorem tate10ActualImageIndex
    [Algebra ℚ k] [Algebra ℚ K] [IsScalarTower ℚ k K]
    [FiniteDimensional ℚ k] [FiniteDimensional ℚ K]
    [FiniteDimensional k K] [CharZero k]
    (i : K →ₐ[k] Ω) (ρ : (Ω ≃ₐ[k] Ω) →* G)
    (d : ℕ) (hd : Module.finrank ℚ K ≤ d) :
    ((tate10Fixing i).map ρ.rangeRestrict).index ≠ 0 ∧
    ((tate10Fixing i).map ρ.rangeRestrict).index ≤ d := by
  apply residueRestrictedImageIndex i ρ d hd
  intro u hu
  exact ⟨u, hu, rfl⟩

end Q473Plus.Cad

