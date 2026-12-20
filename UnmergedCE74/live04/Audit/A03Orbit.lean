import Q473VolumeKernelBranch

namespace Q473Plus.Cad
open scoped Classical
open Fin.CommRing in
theorem a03_ray_orbit_sheets {ι W : Type} [Fintype ι] [AddCommGroup W]
    (ρ : Multiplicative W →* ((ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)))
    (v : W) [NeZero (orderOf (ρ (Multiplicative.ofAdd v)))]
    [Finite (W ⧸ rayThreeKernel ρ)] :
    let Q := W ⧸ rayThreeKernel ρ
    let t : Q := QuotientAddGroup.mk v
    let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples t)
    let e := orderOf (ρ (Multiplicative.ofAdd v))
    ∃ (deg : (Q ⧸ AddSubgroup.zmultiples t) → ℕ)
      (E : (Σ c, Fin e × Fin (deg c)) ≃ Q),
      (∀ c j k, E ⟨c,j,k⟩ + t = E ⟨c,j+1,k⟩) ∧
      ∀ c j k, π (E ⟨c,j,k⟩) = c := by
  let Q := W ⧸ rayThreeKernel ρ
  let t : Q := QuotientAddGroup.mk v
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples t)
  have ht : π t = 0 := by
    change (QuotientAddGroup.mk t : Q ⧸ AddSubgroup.zmultiples t) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨(1 : ℤ), one_zsmul t⟩
  apply rayThreeKernel_branch_step ρ v π
  intro x
  change π (x + t) = π x
  rw [map_add, ht, add_zero]

end Q473Plus.Cad
