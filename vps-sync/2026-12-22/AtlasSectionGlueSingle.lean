import AtlasSectionGlueQuery
namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query
variable {K T : Type} [Field K] [Field T] [Algebra K T] {n : ℕ}

def sectionGlueSingle (overlap : Query K (Fin n)) (left right fi fj : Fin n) :
    Query K (Fin 0) :=
  .all n (Query.rename Sum.inl (.imp overlap (.atom (.zero
    (.sub (.mul (.var left) (.var fi)) (.mul (.var right) (.var fj)))))))

theorem sectionGlueSingle_spec (overlap : Query K (Fin n)) (left right fi fj : Fin n)
    (z : Fin 0 → T) :
    Query.holds id (sectionGlueSingle overlap left right fi fj) z ↔
      ∀ x : Fin n → T, Query.holds id overlap x →
        x left * x fi = x right * x fj := by
  rw [sectionGlueSingle, Query.holds]
  apply forall_congr'
  intro x
  rw [Query.holds_rename]
  have e : (Sum.elim x z) ∘ Sum.inl = x := by funext i; rfl
  rw [e]
  simp only [Query.holds, Test.holds, Formula.poly, map_sub, map_mul,
    MvPolynomial.aeval_X, sub_eq_zero]

#print axioms sectionGlueSingle_spec
end Q473Plus.Effect.Payload
