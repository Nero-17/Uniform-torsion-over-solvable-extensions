import Q473Plus.Effect.SyntaxGateRequest
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
variable {L : Type} [Field L] [Encodable L] [DecidableEq L] {d p : ℕ}
    (solve : Query L Empty → Bool) (eqs : List (Formula L (Fin d)))
    (F : List (Formula L (Fin p))) (ok : HasPresentation F)

theorem syntaxMapGate_checks23 (G : Fin d → Formula L (Fin p)) (q : Formula L (Fin d)) :
    syntaxMapGate solve eqs F ok G q = true ↔
      (∀ f ∈ eqs, syntaxEquality F ok (f.substitute G) (.coeff 0) = true) ∧
      solve (.some d (Query.rename Sum.inl (.both (patchBase eqs) (.atom (.neg (.zero q)))))) = true ∧
      solve (.all d (Query.rename Sum.inl (.imp (patchBase eqs)
        (.imp (.atom (.neg (.zero q))) (projectedChart F G))))) = true := by
  simp only [syntaxMapGate, syntaxAssignment, genericTest, if_true, Bool.and_eq_true, List.all_eq_true]

theorem syntaxMapGate_choice23 (other : Query L Empty → Bool)
    (agree : ∀ q, solve q = other q) (ok' : HasPresentation F) :
    syntaxMapGate solve eqs F ok = syntaxMapGate other eqs F ok' := by
  rw [funext agree]

#print axioms syntaxMapGate_checks23
#print axioms syntaxMapGate_choice23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
