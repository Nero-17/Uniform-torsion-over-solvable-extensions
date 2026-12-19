import Mathlib

namespace Q473.Division

/-- A p-power first takes a lift into the kernel of the auxiliary map.
A second p-power kills its image under the target map. -/
theorem isPGroup_map_of_inf_ker {p : ℕ} {G U B : Type*} [Group G] [Group U] [Group B]
    (H : Subgroup G) (χn : G →* U) (ρ : G →* B)
    (hχ : IsPGroup p (H.map χn)) (hρ : IsPGroup p ((H ⊓ χn.ker).map ρ)) :
    IsPGroup p (H.map ρ) := by
  rintro ⟨_, g, hg, rfl⟩
  obtain ⟨j, hj⟩ := hχ ⟨χn g, Subgroup.mem_map_of_mem χn hg⟩
  have hj' : g ^ (p ^ j) ∈ H ⊓ χn.ker := by
    refine ⟨H.pow_mem hg _, MonoidHom.mem_ker.mpr ?_⟩
    rw [map_pow]
    exact congrArg (fun x : H.map χn => (x : U)) hj
  obtain ⟨k, hk⟩ := hρ ⟨ρ (g ^ (p ^ j)), Subgroup.mem_map_of_mem ρ hj'⟩
  refine ⟨j + k, Subtype.ext ?_⟩
  change (ρ g) ^ (p ^ (j + k)) = 1
  rw [pow_add, pow_mul, ← map_pow]
  exact congrArg (fun x : (H ⊓ χn.ker).map ρ => (x : B)) hk

end Q473.Division
