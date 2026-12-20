import Q473Plus.Effect.FractionDigitEmit
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
set_option maxHeartbeats 2300000 in
theorem fractionGate_isSome_emit23 {L J : Type} [Field L] [Fintype J]
    [Encodable L] [DecidableEq L] [Encodable J] {l n d p : ℕ}
    (test : Formula L (Fin n) → Bool) (B T : J → FractionPair L n)
    (X : Fin l → FractionPair L n) (G : J → Fin d → FractionPair L n)
    (solve : Query L Empty → Bool) (eqs : List (Formula L (Fin d)))
    (F : List (Formula L (Fin p))) (ok : HasPresentation F)
    (emit other : DigitEmit L J l d p) (code : ℕ) :
    (fractionGate test B T X G solve eqs F ok emit code).isSome =
      (fractionGate test B T X G solve eqs F ok other code).isSome := by
  unfold fractionGate
  cases hp : Encodable.decode (α := PlanDigits L d p) code with
  | none => rfl
  | some a =>
    rcases a with ⟨k,mapCode,q⟩
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases hd : Encodable.decode (α := SectionDigits J) k with
    | none => rfl
    | some z =>
      rcases z with ⟨e,b,c,s,W,inv,u⟩
      simp only [Option.bind_some]
      cases hu : Encodable.decode (α := Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → L) u with
      | none => rfl
      | some U =>
        simp only [Option.bind_some]
        split <;> rfl
#print axioms fractionGate_isSome_emit23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
