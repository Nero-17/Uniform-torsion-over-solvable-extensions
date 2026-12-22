import Mathlib
import Q473Plus.Effect.ProductCoordinates

namespace Q473Plus.Effect.Degree

variable {k K I J : Type} [Field k] [Field K] [Algebra k K]
    (y : I → J → K) (W : IntermediateField k K)
    (eq : W = IntermediateField.adjoin k (Set.range fun p : I × J => y p.1 p.2))

def projectionCoordinates (i : I) (j : J) : W :=
  ⟨y i j, by
    rw [eq]
    exact IntermediateField.subset_adjoin k _ ⟨(i,j), rfl⟩⟩

theorem projectionFields_map (i : I) :
    (IntermediateField.adjoin k (Set.range (projectionCoordinates y W eq i))).map W.val =
      IntermediateField.adjoin k (Set.range (y i)) := by
  rw [IntermediateField.adjoin_map, ← Set.range_comp]
  rfl

theorem projectionFields_top :
    (⨆ i, IntermediateField.adjoin k (Set.range (projectionCoordinates y W eq i))) = ⊤ := by
  rw [productCoordinates_adjoin]
  let F := IntermediateField.adjoin k
    (Set.range fun p : I × J => projectionCoordinates y W eq p.1 p.2)
  have image : F.map W.val = W := by
    unfold F
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact eq.symm
  apply top_unique
  intro x _
  have hx : (x : K) ∈ F.map W.val := by rw [image]; exact x.property
  obtain ⟨z,hz,hzx⟩ := hx
  exact (show z = x from Subtype.ext hzx) ▸ (show z ∈ F from hz)

end Q473Plus.Effect.Degree

