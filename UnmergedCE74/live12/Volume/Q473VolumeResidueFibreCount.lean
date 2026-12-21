import Q473VolumePermutationGrouped

open Module
open scoped Classical TensorProduct
namespace Q473Plus.Cad

theorem residue_embedding_cycle_count {K L I C : Type}
    [Field K] [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Fintype I] (branch : I → C) (c : C)
    (points : {i // branch i = c} ≃ (L →ₐ[K] AlgebraicClosure K)) :
    Fintype.card {i // branch i = c} = finrank K L := by
  haveI : Algebra.IsSeparable K L := inferInstance
  rw [Fintype.card_congr points, AlgHom.card K L (AlgebraicClosure K)]

/-- K is the function field of the base divisor.  The split fibre is
indexed by geometric points, with one transverse cycle per point. -/
theorem residue_fibre_cycle_count {K L Ω I C : Type}
    [Field K] [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Field Ω] [Algebra K Ω] [Fintype I] (branch : I → C) (c : C)
    (split : (Ω ⊗[K] L) ≃ₗ[Ω] ({i // branch i = c} → Ω)) :
    Algebra.IsSeparable K L ∧
    Fintype.card {i // branch i = c} = finrank K L ∧
    ∃ i, branch i = c := by
  have count : Fintype.card {i // branch i = c} = finrank K L := by
    let b := Module.finBasis K L
    calc
      _ = finrank Ω ({i // branch i = c} → Ω) := by simp
      _ = finrank Ω (Ω ⊗[K] L) := split.finrank_eq.symm
      _ = Fintype.card (Fin (finrank K L)) :=
        Module.finrank_eq_card_basis (b.baseChange Ω)
      _ = _ := Fintype.card_fin _
  refine ⟨inferInstance, count, ?_⟩
  have positive : 0 < Fintype.card {i // branch i = c} := by
    rw [count]
    exact Module.finrank_pos
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp positive
  exact ⟨i.val, i.property⟩

end Q473Plus.Cad
