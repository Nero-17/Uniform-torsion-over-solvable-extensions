import AtlasSectionGlueTransfer
import CommonSpecialize
import Q473Plus.Effect.PatchRelations
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [IsAlgClosed Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] {n c : ℕ}
def sectionGlueParam (E : List (Formula K (Fin n ⊕ Fin c))) (l r i j : Fin n) : Query K (Fin c) :=
  .all n (.imp (vanishes E) (.atom (.zero (.sub (.mul (.var (.inl l)) (.var (.inl i))) (.mul (.var (.inl r)) (.var (.inl j)))))))
theorem sectionGlueParam_spec (E : List (Formula K (Fin n ⊕ Fin c))) (l r i j : Fin n) (z : Fin c → L) :
    Query.holds id (sectionGlueParam E l r i j) (algebraMap L Ω ∘ z) ↔
    Query.holds id (sectionGlueSingle (vanishes (E.map (specializeGraphParameter z))) l r i j) (Fin.elim0 : Fin 0 → Ω) := by
  rw [sectionGlueSingle_spec, sectionGlueParam, Query.holds]
  apply forall_congr'
  intro x
  have aux (ps : List (Formula L (Fin n))) : Query.holds id (vanishes ps) x ↔ ∀ p ∈ ps, chartExpression x p = 0 := by
    induction ps <;> simp_all [vanishes, Query.holds, Test.holds, Formula.poly, expression_aeval]
  rw [Query.holds, vanishes_spec, aux]
  simp [Query.holds, Test.holds, Formula.poly, sub_eq_zero]
#print axioms sectionGlueParam_spec
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

