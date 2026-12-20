import AtlasFinitePieces

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]

theorem atlasPointCoverLeafTree (b : Ranked K) {ι : Type} (s : Finset ι)
    (U : ι → Set ↥b.family.X) (n : ι → ℕ)
    (cov : ∀ y ∈ b.family.total, ∃ i ∈ s, y ∈ U i)
    (codes : ∀ i ∈ s, ∀ z, b.family.valid z →
      Nonempty (({b.family with total := b.family.total ∩ U i} :
        GeometricFamily K).points z ↪ Fin (n i))) :
    ∃ m, Tree b m ∧ Degree.familyBound b.family m := by
  refine atlasFiniteTree b s (fun i => b.family.total ∩ U i)
    (fun i => .finite (n i)) ?_ ?_ ?_
  · intro i hi k hk
    obtain ⟨z,hz,⟨e⟩⟩ := hk
    obtain ⟨code⟩ := codes i hi z hz
    apply Represents.finite
    have h := Fintype.card_le_of_injective (fun j => code (e j))
      (code.injective.comp e.injective)
    simpa only [Fintype.card_fin] using h
  · intro z _ x
    obtain ⟨i,hi,hu⟩ := cov _ x.property.2
    exact ⟨i,hi,x.property.2,hu⟩
  · intro i hi c hc
    simp [Machine.support] at hc

#print axioms atlasPointCoverLeafTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
