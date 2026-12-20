import HilbertClassifiedCount

namespace Q473Plus.Effect.Payload
open UniformBombieriLang.BirationalTypes

theorem zeroGeneral473 {k E : Type} [Field k] [Field E] [Algebra k E]
    [Algebra.IsAlgebraic k E] [Algebra.EssFiniteType k E] :
    GeneralType k E := by
  refine ⟨IntermediateField.fg_top k E, 0, Fin.elim0, Fin.elim0, 1, 1,
    ?_, ?_, Nat.zero_lt_one, one_ne_zero, ?_, ?_⟩
  · refine ⟨algebraicIndependent_empty_type, ?_⟩
    intro s ind hs
    apply Set.Subset.antisymm hs
    intro a ha
    exact (ind.transcendental (⟨a, ha⟩ : s) (Algebra.IsAlgebraic.isAlgebraic a)).elim
  · ext i
    exact Fin.elim0 i
  · intro O _ _
    refine ⟨1, Fin.elim0, ?_⟩
    simp [Matrix.det_isEmpty]
  · intro i
    exact Fin.elim0 i

theorem chartGeneral473 {k M I : Type} [Field k] [Field M] [Algebra k M]
    [Finite I] (y : I → M)
    (positive : ¬ Algebra.IsAlgebraic k (IntermediateField.adjoin k (Set.range y)) →
      GeneralType k (IntermediateField.adjoin k (Set.range y))) :
    GeneralType k (IntermediateField.adjoin k (Set.range y)) := by
  classical
  by_cases h : Algebra.IsAlgebraic k (IntermediateField.adjoin k (Set.range y))
  · letI := h
    letI : Algebra.EssFiniteType k (IntermediateField.adjoin k (Set.range y)) :=
      IntermediateField.essFiniteType_iff.mpr
        ⟨(Set.finite_range y).toFinset, by rw [Set.Finite.coe_toFinset]⟩
    exact zeroGeneral473
  · exact positive h

#print axioms zeroGeneral473
#print axioms chartGeneral473
end Q473Plus.Effect.Payload
