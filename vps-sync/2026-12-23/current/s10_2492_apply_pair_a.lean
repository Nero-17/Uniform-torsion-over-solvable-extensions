import Mathlib

namespace Q473.S10.RayRetention

/-- Cones are recorded by their sets of nonzero directions modulo positive scaling.
A one-dimensional cone has a singleton direction set. -/
def Subdivision {D : Type*} (F G : Set (Set D)) : Prop :=
  ∀ C ∈ F, ∀ x ∈ C, ∃ B ∈ G, x ∈ B ∧ B ⊆ C

theorem retains {D : Type*} {F G : Set (Set D)} (h : Subdivision F G)
    {v : D} (hv : ({v} : Set D) ∈ F) : ({v} : Set D) ∈ G := by
  obtain ⟨B, hB, hvB, hsub⟩ := h _ hv v (Set.mem_singleton v)
  have he : B = {v} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hvB)
  exact he ▸ hB

theorem retains_chain {D : Type*} {F G : Set (Set D)}
    (h : Relation.ReflTransGen (Subdivision (D := D)) F G)
    {v : D} (hv : ({v} : Set D) ∈ F) : ({v} : Set D) ∈ G := by
  induction h with
  | refl => exact hv
  | tail _ step ih => exact retains step ih

theorem after_regularization {D : Type*} {F G H : Set (Set D)}
    (stars : Relation.ReflTransGen (Subdivision (D := D)) F G)
    (regularization : Subdivision G H) :
    {v : D | ({v} : Set D) ∈ F} ⊆ {v : D | ({v} : Set D) ∈ H} := by
  intro v hv
  exact retains regularization (retains_chain stars hv)

end Q473.S10.RayRetention
