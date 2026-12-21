import Q473Plus.ResidueExtension

namespace Q473Plus.Cad

-- CE74 2994. Restrict the residue representation to the subgroup fixing K.
-- Predecessors: the closed subgroup and its positive degree bound, residue_extension.
theorem residue_range_index25 {G Γ : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [T2Space Γ] (ρ : G →* Γ) (cont : Continuous ρ)
    (U : Subgroup G) (closed : IsClosed (U : Set G)) {d : ℕ}
    (pos : 0 < U.index) (bound : U.index ≤ d) :
    ∃ L : Subgroup ρ.range, L.map ρ.range.subtype = U.map ρ ∧
      IsOpen (L : Set ρ.range) ∧ L.FiniteIndex ∧ L.index ∣ U.index ∧
      0 < L.index ∧ L.index ≤ d := by
  have surj : Function.Surjective ρ.rangeRestrict := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  have hc : Continuous ρ.rangeRestrict :=
    cont.subtype_mk (fun x => ⟨x, rfl⟩)
  obtain ⟨op, hp, le⟩ := Q473Plus.residue_extension ρ.rangeRestrict surj hc U closed pos
  refine ⟨U.map ρ.rangeRestrict, ?_, op, ⟨hp.ne'⟩, U.index_map_dvd surj, hp, le.trans bound⟩
  rw [Subgroup.map_map]
  rfl

end Q473Plus.Cad
