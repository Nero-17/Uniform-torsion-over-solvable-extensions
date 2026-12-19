import Mathlib
import Q473.Group.SolvableLine
import Q473.Group.Degree

/-! # The finite-field line theorem used in Section 5 -/

namespace Q473.GroupTheory

variable {G α k : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    [Fintype α] [DecidableEq α] [Nonempty α] [Field k] [Finite k]

/-- A finite solvable matrix group over a finite field has a common eigenline
after passing to a bounded-index subgroup and extending the coefficient field
by at most the dimension. Both bounds are independent of the characteristic. -/
theorem bounded_eigenline_over_finite_field (A : G →* Matrix α α k)
    (n : ℕ) (hdim : Fintype.card α ≤ n) :
    ∃ H : Subgroup G, H.index ≤ solvableLineBound n ∧
      ∃ L : IntermediateField k (AlgebraicClosure k), FiniteDimensional k L ∧
        Module.finrank k L ≤ Fintype.card α ∧
        ∃ w : α → L, w ≠ 0 ∧ ∀ g ∈ H, ∃ a : L,
          ((A g).map (algebraMap k L)).mulVec w = a • w := by
  classical
  let B : G →* Matrix α α (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).mapMatrix).toMonoidHom.comp A
  let ρ : G →* Module.End (AlgebraicClosure k) (α → AlgebraicClosure k) :=
    { toFun := fun g => (B g).mulVecLin
      map_one' := by rw [map_one, Matrix.mulVecLin_one] <;> rfl
      map_mul' := fun g h => by rw [map_mul, Matrix.mulVecLin_mul] <;> rfl }
  obtain ⟨H, hindex, v, hv, heigen⟩ :=
    exists_eigenline_of_solvable n ρ (by rw [Module.finrank_pi]; exact hdim)
  have hweight : ∀ g : H, ∃ a : AlgebraicClosure k,
      ((A g).map (algebraMap k (AlgebraicClosure k))).mulVec v = a • v :=
    fun g => heigen g g.property
  choose χ hχ using hweight
  obtain ⟨hdegree, ψ, _, w, hw, hline⟩ :=
    weightField_degree_and_descent (fun g : H => A g) χ v hv hχ
  refine ⟨H, hindex, IntermediateField.adjoin k (Set.range χ), ?_, hdegree,
    w, hw, fun g hg => ⟨ψ ⟨g, hg⟩, hline ⟨g, hg⟩⟩⟩
  exact IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)

end Q473.GroupTheory
