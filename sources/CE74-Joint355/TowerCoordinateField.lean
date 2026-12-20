import TowerPullbackFixed

namespace Q473Plus.Cad

theorem tower_coordinate_field {K Ω I : Type} [Field K] [Field Ω]
    [Algebra ℂ K] [Algebra ℂ Ω] (pull : K →ₐ[ℂ] Ω) (y : I → K)
    (generate : IntermediateField.adjoin ℂ (Set.range y) = ⊤) :
    ∀ z : Ω, z ∈ IntermediateField.adjoin ℂ (Set.range fun i => pull (y i)) ↔
      ∃ x : K, pull x = z := by
  let W := IntermediateField.adjoin ℂ (Set.range fun i => pull (y i))
  have le : IntermediateField.adjoin ℂ (Set.range y) ≤ W.comap pull := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    change pull (y i) ∈ W
    exact IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩
  rw [generate] at le
  have rev : W ≤ pull.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨y i, rfl⟩
  intro z
  constructor
  · exact fun hz => rev hz
  · rintro ⟨x, rfl⟩
    exact le (show x ∈ (⊤ : IntermediateField ℂ K) from trivial)

theorem tower_generators_vary {K I : Type} [Field K] [Algebra ℂ K]
    (y : I → K) (generate : IntermediateField.adjoin ℂ (Set.range y) = ⊤)
    (positive : ∃ x : K, Transcendental ℂ x) :
    ∃ i, y i ∉ (⊥ : IntermediateField ℂ K) := by
  by_contra! h
  have le : IntermediateField.adjoin ℂ (Set.range y) ≤ (⊥ : IntermediateField ℂ K) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  rw [generate] at le
  obtain ⟨x, hx⟩ := positive
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp
    (le (show x ∈ (⊤ : IntermediateField ℂ K) from trivial))
  exact hx (isAlgebraic_algebraMap c)

end Q473Plus.Cad
