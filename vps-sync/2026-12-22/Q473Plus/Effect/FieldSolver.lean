import Q473Plus.Effect.CommonField

namespace Q473Plus.Effect.Atlas.Query

theorem solver_after_embedding {R k l : Type} [Field k] [Field l]
    (c : R → k) (ι : k →+* l) (solver : Query R Empty → Bool)
    (correct : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω],
      ∀ q, solver q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (Ω : Type) [Field Ω] [Algebra l Ω] [IsAlgClosed Ω] (q : Query R Empty) :
    solver q = true ↔ holds (ι ∘ c) q (Empty.elim : Empty → Ω) := by
  let _ : Algebra k Ω := ((algebraMap l Ω).comp ι).toAlgebra
  exact (correct Ω q).trans (holds_common_field c (ι ∘ c) (Ω := Ω)
    (fun _ => rfl) q Empty.elim)

end Q473Plus.Effect.Atlas.Query
