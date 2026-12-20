import AtlasSectionGlueTransfer

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query

variable {K Ω T : Type} [Field K] [Field Ω] [Field T]
  [Algebra K Ω] [Algebra K T] [IsAlgClosed Ω] [IsAlgClosed T] {n : ℕ}

omit [IsAlgClosed T] in
private theorem allPowerTests (tests excluded : Query K (Fin n)) (z : Fin 0 → T) :
    Query.holds id (.all n (Query.rename Sum.inl (.imp tests excluded))) z ↔
      ∀ x : Fin n → T, Query.holds id tests x → Query.holds id excluded x := by
  rw [Query.holds]
  apply forall_congr'
  intro x
  rw [Query.holds_rename]
  have e : (Sum.elim x z) ∘ Sum.inl = x := by funext i; rfl
  rw [e]
  simp only [Query.holds]

theorem powerWitnessTransfer (tests excluded : Query K (Fin n))
    (x : Fin n → Ω) (good : Query.holds id tests x)
    (avoid : ¬ Query.holds id excluded x) :
    ∃ y : Fin n → T, Query.holds id tests y ∧ ¬ Query.holds id excluded y := by
  classical
  by_contra none
  have h := (allPowerTests tests excluded (Fin.elim0 : Fin 0 → T)).mpr
    (fun y hy => by
      by_contra bad
      exact none ⟨y, hy, bad⟩)
  have back := (closedQueryTransfer _ (Fin.elim0 : Fin 0 → T)
    (Fin.elim0 : Fin 0 → Ω)).mp h
  exact avoid ((allPowerTests tests excluded (Fin.elim0 : Fin 0 → Ω)).mp back x good)

#print axioms powerWitnessTransfer
end Q473Plus.Effect.Payload
