import Mathlib

/-!
# Restricting the images at a fixed division level

The exponent killing an element of the original image also kills the
corresponding element of every image obtained by enlarging the kernel.
-/

namespace Q473.Division

variable {p : ℕ} {G D B C : Type*} [Group G] [Group D] [Group B] [Group C]

/-- An image remains a p-group after enlarging the kernel. -/
theorem pgroup_of_kernel_le (H : Subgroup G) (ρ : G →* B) (σ : G →* C)
    (hker : ρ.ker ≤ σ.ker) (hp : IsPGroup p (H.map ρ)) :
    IsPGroup p (H.map σ) := by
  intro y
  obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.property
  obtain ⟨n, hn⟩ := hp ⟨ρ x, Subgroup.mem_map_of_mem ρ hx⟩
  have hxker : x ^ p ^ n ∈ ρ.ker := by
    rw [MonoidHom.mem_ker, map_pow]
    exact congrArg (fun z : H.map ρ => (z : B)) hn
  refine ⟨n, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, Subgroup.coe_one, ← hxy, ← map_pow]
  exact MonoidHom.mem_ker.mp (hker hxker)

/-- Passing to a subgroup preserves the p-group condition. -/
theorem pgroup_of_subgroup {H L : Subgroup G} (hle : L ≤ H) (hp : IsPGroup p H) :
    IsPGroup p L :=
  hp.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- Restricting the source of a representation to a smaller subgroup. -/
theorem pgroup_of_restriction {H L : Subgroup G} (ρ : G →* B)
    (hle : L ≤ H) (hp : IsPGroup p (H.map ρ)) : IsPGroup p (L.map ρ) :=
  pgroup_of_subgroup (Subgroup.map_mono hle) hp

/-- The image after base change is contained in the original image. -/
theorem pgroup_of_base_change (f : D →* G) (H : Subgroup G) (ρ : G →* B)
    (hp : IsPGroup p (H.map ρ)) : IsPGroup p ((H.comap f).map (ρ.comp f)) := by
  rw [← Subgroup.map_map]
  exact pgroup_of_restriction ρ (Subgroup.map_comap_le f H) hp

/-- Base change followed by passage to a subvariety at the same division level. -/
theorem pgroup_of_subvariety (f : D →* G) (H : Subgroup G) (ρ : G →* B) (σ : D →* C)
    (hker : (ρ.comp f).ker ≤ σ.ker) (hp : IsPGroup p (H.map ρ)) :
    IsPGroup p ((H.comap f).map σ) :=
  pgroup_of_kernel_le (H.comap f) (ρ.comp f) σ hker (pgroup_of_base_change f H ρ hp)

end Q473.Division
