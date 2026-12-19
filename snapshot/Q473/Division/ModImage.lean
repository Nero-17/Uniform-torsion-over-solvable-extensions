import Mathlib

namespace Q473.Division

/-- The commutator of the image lies in the image of the kernel of every
abelian character. A finite p-group there makes the whole image solvable. -/
theorem solvable_range_of_pgroup_ker {p : ℕ} [Fact p.Prime] {G U B : Type*}
    [Group G] [CommGroup U] [Group B] [Finite B] (χ : G →* U) (ρ : G →* B)
    (hp : IsPGroup p (χ.ker.map ρ)) : Group.IsSolvable ρ.range := by
  have hle : commutator ρ.range ≤ (χ.ker.map ρ).comap ρ.range.subtype := by
    rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_subtype_commutator,
      ← map_commutator_eq ρ]
    exact Subgroup.map_mono (Group.Abelianization.commutator_le_ker χ)
  have hcomm : IsPGroup p (commutator ρ.range) := hp.comap_subtype.to_le hle
  let _ := hcomm.isNilpotent
  apply Group.isSolvable_of_ker_le_range (commutator ρ.range).subtype Group.Abelianization.of
  rw [Group.Abelianization.ker_of, Subgroup.range_subtype]

end Q473.Division
