import Q473Plus.Effect.ChartTensorSection
import Q473Plus.Effect.OverlapCoordinate
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.Payload
open scoped nonZeroDivisors
variable {k K I : Type} [Field k] [Field K] [Algebra k K] [Fintype I] (A : Subring K)
  (n m : I → ℕ) {r s : ℕ}
  (b : Module.Basis (Fin r) K (KaehlerDifferential k K))
  (c : Module.Basis (Fin s) K (KaehlerDifferential k K))
set_option maxHeartbeats 900000
theorem block_transition_le (reg : ∀ j l, b.coord j (c l) ∈ A) :
    Submodule.span A (Set.range (blockBasis n m c)) ≤
    Submodule.span A (Set.range (blockBasis n m b)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨q,rfl⟩
  let V := Submodule.span A (Set.range (blockBasis n m b))
  have h (p) : (blockBasis n m b).coord p (blockBasis n m c q) ∈ A := by
    unfold blockBasis
    simp only [Basis.piTensorProduct_apply, blockDual_coord, blockDual_apply]
    exact A.prod_mem fun i _ => A.prod_mem fun j _ => A.prod_mem fun l _ => reg _ _
  obtain ⟨x,hx⟩ := chart_tensor_section A n m b _ h V.subtype
    (fun p => ⟨⟨_,Submodule.subset_span (Set.mem_range_self p)⟩,rfl⟩)
  rw [← hx]
  exact x.property

theorem overlap_blocks_eq {R : Type} [CommRing R] [Algebra k R] [Algebra R K]
    [IsScalarTower k R K] [IsFractionRing R K]
    (im : ∀ x : R, algebraMap R K x ∈ A)
    (b : Module.Basis (Fin r) R (KaehlerDifferential k R))
    (c : Module.Basis (Fin s) R (KaehlerDifferential k R)) :
    Submodule.span A (Set.range (blockBasis n m (overlapBasis K (nonZeroDivisors R) b))) =
    Submodule.span A (Set.range (blockBasis n m (overlapBasis K (nonZeroDivisors R) c))) := by
  apply le_antisymm
  · apply block_transition_le
    intro j l
    simpa [Module.Basis.coord_apply, overlapBasis] using im (c.coord j (b l))
  · apply block_transition_le
    intro j l
    simpa [Module.Basis.coord_apply, overlapBasis] using im (b.coord j (c l))
#print axioms block_transition_le
#print axioms overlap_blocks_eq
end Q473Plus.Effect.Degree
