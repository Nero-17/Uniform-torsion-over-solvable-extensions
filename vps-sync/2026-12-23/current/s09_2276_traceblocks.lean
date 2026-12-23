import Mathlib

namespace Q473.CE74.TraceBlocks2276

variable {ι O : Type*} [CommRing O] (m n : ι → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) O)

abbrev Index := Σ i, Fin (m i) × Fin (n i)

noncomputable def repeated : Matrix (Index m n) (Index m n) O := by
  classical
  exact Matrix.of fun x y =>
    if h : y.1 = x.1 then
      if x.2.1 = Fin.cast (congrArg m h) y.2.1 then
        A x.1 x.2.2 (Fin.cast (congrArg n h) y.2.2)
      else 0
    else 0

@[simp] theorem repeated_diag (x : Index m n) :
    repeated m n A x x = A x.1 x.2.2 x.2.2 := by
  simp [repeated]

variable [Fintype ι] (K : Type*) [Field K] [Algebra O K]

theorem trace_map :
    Matrix.trace ((repeated m n A).map (algebraMap O K)) =
      algebraMap O K (∑ i, m i • Matrix.trace (A i)) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, repeated_diag,
    Index, Fintype.sum_sigma, Fintype.sum_prod_type, map_sum, map_nsmul]
  simp

theorem trace_mem_range :
    Matrix.trace ((repeated m n A).map (algebraMap O K)) ∈
      Set.range (algebraMap O K) := by
  exact ⟨∑ i, m i • Matrix.trace (A i), (trace_map m n A K).symm⟩

end Q473.CE74.TraceBlocks2276
