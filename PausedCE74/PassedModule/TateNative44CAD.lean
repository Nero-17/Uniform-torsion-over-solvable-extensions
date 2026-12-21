import TateNative38Model
namespace Q473Plus.Cad.Fiber7

theorem finiteRestrictions44 {I C : Type*} [Group C]
    {G D : I → Type*} [∀ i, Group (G i)] [∀ i, Group (D i)]
    (ρ : ∀ i, G i →* C) (r : ∀ i, D i →* G i) (d : ℕ)
    (cad : (Set.range (fun i => (ρ i).range)).Finite)
    (small : ∀ U ∈ Set.range (fun i => (ρ i).range),
      {V : Subgroup U | V.FiniteIndex ∧ V.index ≤ d}.Finite)
    (bound : ∀ i, ((ρ i).rangeRestrict.comp (r i)).range.FiniteIndex ∧
      ((ρ i).rangeRestrict.comp (r i)).range.index ≤ d) :
    (Set.range (fun i => ((ρ i).comp (r i)).range)).Finite := by
  have union : (⋃ U ∈ Set.range (fun i => (ρ i).range),
      (fun V : Subgroup U => V.map U.subtype) ''
        {V : Subgroup U | V.FiniteIndex ∧ V.index ≤ d}).Finite := by
    apply Set.Finite.biUnion cad
    intro U hu
    exact (small U hu).image _
  apply union.subset
  rintro _ ⟨i, rfl⟩
  refine Set.mem_iUnion.mpr ⟨(ρ i).range, Set.mem_iUnion.mpr ⟨⟨i, rfl⟩,
    ⟨((ρ i).rangeRestrict.comp (r i)).range, bound i, ?_⟩⟩⟩
  ext y
  constructor
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(ρ i).rangeRestrict (r i x), ⟨x, rfl⟩, rfl⟩

end Q473Plus.Cad.Fiber7
