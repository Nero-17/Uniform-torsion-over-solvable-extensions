import TowerPeriod25Dense

namespace Q473Plus.Cad

/-- Finite images are closed even for the non-Hausdorff Zariski topology. -/
theorem geoLie_infinite_image {Γ X : Type*} [TopologicalSpace X] [T1Space X]
    [Infinite X] (projection : Γ → X) (dense : DenseRange projection) :
    (Set.range projection).Infinite := by
  intro fin
  have full : Set.range projection = Set.univ :=
    fin.isClosed.closure_eq.symm.trans dense.closure_eq
  rw [full] at fin
  exact Set.infinite_univ fin

/-- A missing simple summand would give a zero-dimensional compact image
on the corresponding adjoint factor. -/
theorem geoLie_all_factors {ι Γ L : Type*} [CompleteLattice L]
    (simple : ι → L) (lie : L) (adjoint : ι → Type*)
    [∀ i, TopologicalSpace (adjoint i)] [∀ i, T1Space (adjoint i)]
    [∀ i, Infinite (adjoint i)] (projection : ∀ i, Γ → adjoint i)
    (dense : ∀ i, DenseRange (projection i))
    (missing : ∀ i, ¬ simple i ≤ lie → (Set.range (projection i)).Finite)
    (span : (⨆ i, simple i) = ⊤) :
    (∀ i, simple i ≤ lie) ∧ lie = ⊤ := by
  have contains : ∀ i, simple i ≤ lie := by
    intro i
    by_contra absent
    exact geoLie_infinite_image (projection i) (dense i) (missing i absent)
  exact ⟨contains, top_unique (span ▸ (iSup_le contains : (⨆ i, simple i) ≤ lie))⟩

end Q473Plus.Cad
