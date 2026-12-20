import Legendre473ProperProjective

open AlgebraicGeometry MvPolynomial

namespace Q473Plus.Effect.RankTables

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "G" => homogeneousSubmodule (Fin 2) ℚ

theorem legendre473_projective_line_cover :
    Proj.basicOpen G (X (0 : Fin 2)) ⊔ Proj.basicOpen G (X (1 : Fin 2)) = ⊤ := by
  have h : (⨆ i : Fin 2, Proj.basicOpen G (X i)) = ⊤ := by
    refine Proj.iSup_basicOpen_eq_top' G (X : Fin 2 → MvPolynomial (Fin 2) ℚ)
      (fun i => ⟨1, isHomogeneous_X _ _⟩) ?_
    apply top_unique
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C r =>
      exact Subalgebra.algebraMap_mem _ (⟨C r, isHomogeneous_C _ _⟩ : G 0)
    | add _ _ ha hb => exact add_mem ha hb
    | mul_X _ i ha => exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)
  apply top_unique
  refine h.ge.trans (iSup_le ?_)
  exact Fin.forall_fin_two.mpr ⟨le_sup_left, le_sup_right⟩

theorem legendre473_projective_line_overlap :
    Proj.basicOpen G (X (0 : Fin 2)) ⊓ Proj.basicOpen G (X (1 : Fin 2)) =
      Proj.basicOpen G (X (0 : Fin 2) * X (1 : Fin 2)) :=
  (Proj.basicOpen_mul G _ _).symm

end Q473Plus.Effect.RankTables
