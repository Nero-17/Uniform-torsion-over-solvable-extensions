import TowerPeriod26FIndex

namespace Q473Plus.Cad

variable {k K Ω G : Type*} [Field k] [Field K] [Field Ω] [Group G]
    [Algebra k K] [Algebra k Ω]
    (i : K →ₐ[k] Ω) (ρ : (Ω ≃ₐ[k] Ω) →* G)

def residueFixing53 : Subgroup (Ω ≃ₐ[k] Ω) where
  carrier := {u | ∀ x : K, u (i x) = i x}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro u v hu hv x
    change u (v (i x)) = i x
    rw [hv x, hu x]
  inv_mem' := by
    intro u hu x
    change u.symm (i x) = i x
    exact u.symm_apply_eq.mpr (hu x).symm

def residueImage53 : Subgroup ρ.range :=
  (residueFixing53 i).map ρ.rangeRestrict

theorem residueImage53_set :
    (ρ.range.subtype '' (residueImage53 i ρ : Set ρ.range)) =
      {g : G | ∃ u : Ω ≃ₐ[k] Ω, (∀ x : K, u (i x) = i x) ∧ ρ u = g} := by
  ext g
  constructor
  · rintro ⟨a, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨ρ.rangeRestrict u, ⟨u, hu, rfl⟩, rfl⟩

theorem residueImage53_index
    [Algebra ℚ k] [Algebra ℚ K] [IsScalarTower ℚ k K]
    [FiniteDimensional ℚ k] [FiniteDimensional ℚ K]
    [FiniteDimensional k K] [CharZero k]
    (d : ℕ) (hd : Module.finrank ℚ K ≤ d) :
    (residueImage53 i ρ).index ≠ 0 ∧ (residueImage53 i ρ).index ≤ d :=
  residueRestrictedImageIndex i ρ d hd (residueImage53 i ρ)
    (fun u hu => ⟨u, hu, rfl⟩)

end Q473Plus.Cad
