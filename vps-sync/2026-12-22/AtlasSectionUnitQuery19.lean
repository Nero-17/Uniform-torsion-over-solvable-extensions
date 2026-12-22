import AtlasSectionTestList19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R] [IsDomain R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c : ℕ}
def regularSectionQuery19 (E : List (Formula K (Fin b ⊕ Fin c)))
    (num den inv : Formula K (Fin b ⊕ Fin c)) : Query K (Fin c) :=
  sectionTests19 E (fun _ : Fin 1 => .sub (.mul den inv) (.coeff 1)) (fun _ : Fin 1 => num)

theorem regularSectionQuery19_iff (y : Fin c → L) (E : List (Formula K (Fin b ⊕ Fin c)))
    (num den inv : Formula K (Fin b ⊕ Fin c))
    (x : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter y))) :
    Query.holds id (regularSectionQuery19 E num den inv) (algebraMap L Ω ∘ y) ↔
      chartExpression x (specializeGraphParameter y den) *
        chartExpression x (specializeGraphParameter y inv) = 1 ∧
      chartExpression x (specializeGraphParameter y num) ≠ 0 := by
  unfold regularSectionQuery19
  rw [sectionTests19_iff y _ _ _ x full rel]
  simp [specializeGraphParameter,chartExpression,sub_eq_zero]
#print axioms regularSectionQuery19_iff
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
