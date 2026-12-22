import AtlasSectionGate19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R] [IsDomain R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m n : ℕ}
def sectionTests19 (E : List (Formula K (Fin b ⊕ Fin c)))
    (zero : Fin m → Formula K (Fin b ⊕ Fin c))
    (nz : Fin n → Formula K (Fin b ⊕ Fin c)) : Query K (Fin c) :=
  .both (overlapConj 1 fun i =>
      .imp (sectionPointQuery E (zero i)) (.atom (.zero (.coeff 1))))
    (overlapConj 1 fun i => sectionPointQuery E (nz i))

theorem sectionTests19_iff (y : Fin c → L) (E : List (Formula K (Fin b ⊕ Fin c)))
    (zero : Fin m → Formula K (Fin b ⊕ Fin c))
    (nz : Fin n → Formula K (Fin b ⊕ Fin c))
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y))) :
    Query.holds id (sectionTests19 E zero nz) (algebraMap L Ω ∘ y) ↔
      (∀ i, chartExpression x (specializeGraphParameter y (zero i)) = 0) ∧
      (∀ i, chartExpression x (specializeGraphParameter y (nz i)) ≠ 0) := by
  letI := sectionFinite19 x full
  have point (w : Formula K (Fin b ⊕ Fin c)) :
      Query.holds id (sectionPointQuery E w) (algebraMap L Ω ∘ y) ↔
        chartExpression x (specializeGraphParameter y w) ≠ 0 := by
    constructor
    · intro hit h
      obtain ⟨φ,hφ⟩ := sectionPointEval y E w x full rel hit
      exact hφ ((congrArg φ h).trans (map_zero φ))
    · exact sectionPointBack y E w x full rel _ rfl
  rw [sectionTests19,Query.holds,overlapConj_base,overlapConj_base]
  simp only [Query.holds,point,Test.holds,Formula.poly,id_eq,map_one,one_ne_zero,
    imp_false,not_not]
#print axioms sectionTests19_iff
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
