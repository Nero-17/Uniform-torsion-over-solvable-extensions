import Mathlib

namespace Q473.CE74.Descend2225

theorem descend_common_line {K : Type*} [Field K]
    {I J : Type*} [Finite I] [Fintype J]
    (A : I → Matrix J J K) (w : J → AlgebraicClosure K)
    (μ : I → AlgebraicClosure K) (hw : w ≠ 0)
    (eq : ∀ i j, (∑ k, algebraMap K (AlgebraicClosure K) (A i j k) * w k) =
      μ i * w j) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ (v : J → E) (ν : I → E), v ≠ 0 ∧
        (∀ j, (v j : AlgebraicClosure K) = w j) ∧
        (∀ i, (ν i : AlgebraicClosure K) = μ i) ∧
        ∀ i j, (∑ k, algebraMap K E (A i j k) * v k) = ν i * v j := by
  let S := Set.range w ∪ Set.range μ
  letI : Finite S := ((Set.finite_range w).union (Set.finite_range μ)).to_subtype
  let E := IntermediateField.adjoin K S
  have fd : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (S := S)
      (fun x _ => Algebra.IsIntegral.isIntegral x)
  let v : J → E := fun j =>
    ⟨w j, IntermediateField.subset_adjoin K S (Or.inl ⟨j, rfl⟩)⟩
  let ν : I → E := fun i =>
    ⟨μ i, IntermediateField.subset_adjoin K S (Or.inr ⟨i, rfl⟩)⟩
  refine ⟨E, fd, v, ν, ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · intro hz
    apply hw
    funext j
    exact congrArg (fun z : E => (z : AlgebraicClosure K)) (congrFun hz j)
  · intro i j
    apply Subtype.ext
    rw [IntermediateField.coe_sum]
    exact eq i j

#print axioms descend_common_line
end Q473.CE74.Descend2225
