import MetricAnalytic

namespace Q473Plus.Effect.RankTables
open Module

variable {V U : Type} [AddCommGroup V] [AddCommGroup U] [Module ℝ U]
    {n : ℕ}

theorem metric_lattice_basis (Λ : AddSubgroup V) (i : V →+ U)
    (basis : Λ ≃ₗ[ℤ] (Fin n → ℤ))
    (indep : LinearIndependent ℝ (fun j : Fin n => i (basis.symm (Pi.single j 1)).val))
    (full : Submodule.span ℝ (i '' (Λ : Set V)) = ⊤) :
    ∃ w : Basis (Fin n) ℝ U, ∀ j, i (basis.symm (Pi.single j 1)).val = w j := by
  let v : Fin n → U := fun j => i (basis.symm (Pi.single j 1)).val
  have spans : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← full]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    let y : Λ := ⟨x, hx⟩
    have decomp : (∑ j, basis y j • basis.symm (Pi.single j 1)) = y := by
      apply basis.injective
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    let f : Λ →+ U := i.comp Λ.subtype
    change f y ∈ _
    have eq := congrArg f decomp
    rw [← eq, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_zsmul]
    exact (Submodule.span ℝ (Set.range v)).toAddSubgroup.zsmul_mem
      (Submodule.subset_span (Set.mem_range_self j)) _
  refine ⟨Basis.mk indep spans, fun j => ?_⟩
  rw [Basis.mk_apply]

end Q473Plus.Effect.RankTables
