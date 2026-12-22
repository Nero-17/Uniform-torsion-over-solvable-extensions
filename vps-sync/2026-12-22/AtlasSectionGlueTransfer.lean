import AtlasSectionGlueSingle
import Q473Plus.Effect.LefschetzQuery

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query
variable {K Ω T : Type} [Field K] [Field Ω] [Field T]
  [Algebra K Ω] [Algebra K T] [IsAlgClosed Ω] [IsAlgClosed T] {n : ℕ}

theorem closedQueryTransfer (q : Query K (Fin 0)) (z : Fin 0 → Ω) (w : Fin 0 → T) :
    Query.holds id q z ↔ Query.holds id q w := by
  let f : Fin 0 → Empty := Fin.elim0
  have h := lefschetz_query id Ω T (q.rename f)
  rw [holds_rename, holds_rename] at h
  have hz : (Empty.elim : Empty → Ω) ∘ f = z := Subsingleton.elim _ _
  have hw : (Empty.elim : Empty → T) ∘ f = w := Subsingleton.elim _ _
  rwa [hz, hw] at h

theorem sectionGlueTransfer (overlap : Query K (Fin n)) (left right fi fj : Fin n)
    (z : Fin 0 → Ω)
    (valid : Query.holds id (sectionGlueSingle overlap left right fi fj) z) :
    ∀ x : Fin n → T, Query.holds id overlap x →
      x left * x fi = x right * x fj := by
  exact (sectionGlueSingle_spec overlap left right fi fj (Fin.elim0 : Fin 0 → T)).mp
    ((closedQueryTransfer _ z (Fin.elim0 : Fin 0 → T)).mp valid)

#print axioms closedQueryTransfer
#print axioms sectionGlueTransfer
end Q473Plus.Effect.Payload
