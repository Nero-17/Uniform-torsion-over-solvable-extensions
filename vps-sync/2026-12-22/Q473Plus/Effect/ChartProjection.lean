import Q473Plus.Effect.HilbertChartFirst

namespace Q473Plus.Effect.Atlas.Query
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] {q : ℕ}

def chartProjection (pick : Fin q → I) (coords : I → Fin q → K) (i : I) : I → K :=
  ∑ j, coords i j • Pi.single (pick j) 1

theorem chartProjection_span (D : Submodule K (I → K)) (pick : Fin q → I)
    (coords : I → Fin q → K)
    (hp : ∀ i, D.mkQ (chartProjection pick coords i) = D.mkQ (Pi.single i 1))
    (hi : LinearIndependent K (fun j => D.mkQ (Pi.single (pick j) 1))) :
    D = Submodule.span K (Set.range fun i => Pi.single i 1 - chartProjection pick coords i) := by
  apply le_antisymm
  · intro v hv
    have expand : (∑ i, v i • (Pi.single i 1 : I → K)) = v := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    have collect :
        (∑ i, v i • chartProjection pick coords i) =
        ∑ j, (∑ i, v i * coords i j) • (Pi.single (pick j) 1 : I → K) := by
      simp only [chartProjection,Finset.smul_sum,smul_smul,Finset.sum_smul]
      rw [Finset.sum_comm]
    have zero : D.mkQ (∑ i, v i • chartProjection pick coords i) = 0 := by
      have h : D.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hv
      rw [← expand] at h
      simpa only [map_sum,map_smul,hp] using h
    rw [collect,map_sum] at zero
    simp only [map_smul] at zero
    have hz := Fintype.linearIndependent_iff.mp hi (fun j => ∑ i, v i * coords i j) zero
    have eq : (∑ i, v i • (Pi.single i 1 - chartProjection pick coords i)) = v := by
      simp only [smul_sub,Finset.sum_sub_distrib,expand,collect,hz,zero_smul,
        Finset.sum_const_zero,sub_zero]
    rw [← eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero D).mp
    change D.mkQ (Pi.single i 1 - chartProjection pick coords i) = 0
    rw [map_sub,hp,sub_self]
end Q473Plus.Effect.Atlas.Query

