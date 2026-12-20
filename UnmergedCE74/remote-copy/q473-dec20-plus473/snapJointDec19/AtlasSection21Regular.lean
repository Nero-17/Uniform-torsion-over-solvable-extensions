import AtlasSectionUnitQuery19
import AtlasParamPull
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {b c d : ℕ}
theorem sectionPointQuery_append21 (z : Fin c → Ω) (u : Fin d → Ω)
    (E : List (Formula K (Fin b ⊕ Fin c))) (P : Formula K (Fin b ⊕ Fin c)) :
    Query.holds id (sectionPointQuery
      (E.map fun p => p.relabel (Sum.map id (Fin.castAdd d)))
      (P.relabel (Sum.map id (Fin.castAdd d)))) (Fin.append z u) ↔
    Query.holds id (sectionPointQuery E P) z := by
  have left : Fin.append z u ∘ Fin.castAdd d = z := by funext j; simp
  refine (sectionPointQuery_spec (Ω := Ω) (Fin.append z u)
    (E.map fun p => p.relabel (Sum.map id (Fin.castAdd d)))
    (P.relabel (Sum.map id (Fin.castAdd d)))).trans ?_
  rw [specializeGraphParameter_relabel_list, specializeGraphParameter_relabel, left]
  exact (sectionPointQuery_spec (Ω := Ω) z E P).symm

theorem regularSectionQuery19_append21 (z : Fin c → Ω) (u : Fin d → Ω)
    (E : List (Formula K (Fin b ⊕ Fin c))) (P Q W : Formula K (Fin b ⊕ Fin c)) :
    Query.holds id (regularSectionQuery19
      (E.map fun p => p.relabel (Sum.map id (Fin.castAdd d)))
      (P.relabel (Sum.map id (Fin.castAdd d)))
      (Q.relabel (Sum.map id (Fin.castAdd d)))
      (W.relabel (Sum.map id (Fin.castAdd d)))) (Fin.append z u) ↔
    Query.holds id (regularSectionQuery19 E P Q W) z := by
  have hz := sectionPointQuery_append21 z u E (.sub (.mul Q W) (.coeff 1))
  simp only [Formula.relabel] at hz
  unfold regularSectionQuery19 sectionTests19
  rw [Query.holds, overlapConj_base, overlapConj_base]
  conv => rhs; rw [Query.holds, overlapConj_base, overlapConj_base]
  simp only [Query.holds, Test.holds, Formula.poly, hz, sectionPointQuery_append21 z u E P,
    id_eq, map_one, one_ne_zero]
#print axioms regularSectionQuery19_append21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
