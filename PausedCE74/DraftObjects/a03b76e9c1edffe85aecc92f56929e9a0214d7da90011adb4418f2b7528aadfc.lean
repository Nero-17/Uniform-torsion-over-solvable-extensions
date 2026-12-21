import Q473Plus.Cad.BettiCharts

namespace Q473Plus.Cad

variable {G A : Type*} [Group G] [Group A]

theorem cad_range_index_dvd (f : G →* A) (L : Subgroup G) :
    (L.map f.rangeRestrict).index ∣ L.index := by
  rw [← Subgroup.index_comap_of_surjective _ f.rangeRestrict_surjective]
  apply Subgroup.index_dvd_of_le
  intro x hx
  exact ⟨x, hx, rfl⟩

theorem cad_range_lift_image (f : G →* A) (L : Subgroup G) :
    (L.map f.rangeRestrict).map f.range.subtype = L.map f := by
  rw [Subgroup.map_map]
  rfl

variable [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]

/-- The actual target is the compact image of the chart homomorphism.
No openness of that image in the ambient group is required. -/
theorem cad_open_range (f : G →* A) (hf : Continuous f)
    (L : Subgroup G) (closed : IsClosed (L : Set G)) [L.FiniteIndex] :
    CompactSpace f.range ∧ Continuous f.rangeRestrict ∧
      IsClosed (L.map f.rangeRestrict : Set f.range) ∧
      IsOpen (L.map f.rangeRestrict : Set f.range) ∧
      (L.map f.rangeRestrict).index ≤ L.index := by
  have cont : Continuous f.rangeRestrict := hf.subtype_mk _
  have compact : CompactSpace f.range := f.rangeRestrict_surjective.compactSpace cont
  have hc : IsClosed (L.map f.rangeRestrict : Set f.range) :=
    (closed.isCompact.image cont).isClosed
  have div := cad_range_index_dvd f L
  have pos : L.index ≠ 0 := by
    obtain ⟨hne⟩ := (inferInstance : L.FiniteIndex)
    exact hne
  haveI : (L.map f.rangeRestrict).FiniteIndex := by
    constructor
    intro hz
    rw [hz, zero_dvd_iff] at div
    exact pos div
  exact ⟨compact, cont, hc, (L.map f.rangeRestrict).isOpen_of_isClosed_of_finiteIndex hc,
    Nat.le_of_dvd (Nat.pos_of_ne_zero pos) div⟩

end Q473Plus.Cad
