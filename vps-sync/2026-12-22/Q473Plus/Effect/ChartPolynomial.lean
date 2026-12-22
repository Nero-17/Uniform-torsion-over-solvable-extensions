import Mathlib

namespace Q473Plus.Effect.Atlas.Query

theorem chart_polynomial {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]
    (L : (I → K) →ₗ[K] MvPolynomial J K) (D : Submodule K (I → K)) (v : I → I → K)
    (hd : D = Submodule.span K (Set.range fun i => Pi.single i 1 - v i)) :
    Ideal.span (L '' (D : Set (I → K))) =
      Ideal.span (Set.range fun i => L (Pi.single i 1) - ∑ j, v i j • L (Pi.single j 1)) := by
  have expansion (i : I) :
      L (Pi.single i 1 - v i) = L (Pi.single i 1) - ∑ j, v i j • L (Pi.single j 1) := by
    have hv : ∑ j, v i j • (Pi.single j 1 : I → K) = v i := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have he := congrArg L hv
    rw [map_sum] at he
    simp only [map_smul] at he
    rw [map_sub, he]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    change u ∈ D at hu
    rw [hd] at hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      rw [expansion]
      exact Ideal.subset_span (Set.mem_range_self i)
    | zero => simp
    | add u w _ _ ih ik =>
      rw [map_add]
      exact add_mem ih ik
    | smul a u _ ih =>
      rw [map_smul, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ ih
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [← expansion]
    apply Ideal.subset_span
    refine ⟨Pi.single i 1 - v i, ?_, rfl⟩
    rw [hd]
    exact Submodule.subset_span (Set.mem_range_self i)

end Q473Plus.Effect.Atlas.Query



