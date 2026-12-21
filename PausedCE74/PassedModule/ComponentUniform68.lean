import ComponentDim65
import ComponentClosedDim65
import ComponentCover65

namespace Q473.Strata
open Q473Plus.Effect.Payload.GeometricFamily.Ranked TopologicalSpace Topology

theorem componentUniform68 {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (U : Set X) (ho : IsOpen U) (d : ℕ)
    (parent : topologicalKrullDim X < d)
    (hit : ∀ C ∈ irreducibleComponents X,
      ¬ topologicalKrullDim ↥C < d.pred → (C ∩ U).Nonempty) :
    topologicalKrullDim ↥(Uᶜ : Set X) < d.pred := by
  obtain ⟨S, eqS, cover, specs, _⟩ := componentCover65 X
  apply finiteClosedCoverDim65 S U d.pred (fun C hc => (specs C hc).2) cover
  apply componentDim65 S U ho d parent
  · intro C hc
    exact isIrreducible_iff_irreducibleSpace.mp (specs C hc).1
  · intro C hc
    by_cases h : topologicalKrullDim ↥C < d.pred
    · exact Or.inl h
    · exact Or.inr (hit C (by rw [← eqS]; exact hc) h)

theorem componentInducing68 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NoetherianSpace X] (U : Set X) (ho : IsOpen U) (d : ℕ)
    (parent : topologicalKrullDim X < d)
    (hit : ∀ C ∈ irreducibleComponents X,
      ¬ topologicalKrullDim ↥C < d.pred → (C ∩ U).Nonempty)
    (f : Y → ↥(Uᶜ : Set X)) (hf : IsInducing f) :
    topologicalKrullDim Y < d.pred :=
  lt_of_le_of_lt hf.topologicalKrullDim_le (componentUniform68 U ho d parent hit)

end Q473.Strata
