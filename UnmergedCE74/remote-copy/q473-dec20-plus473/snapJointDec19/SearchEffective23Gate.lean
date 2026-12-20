import Q473Plus.Effect.FractionGate
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
variable {L J : Type} [Field L] [Fintype J]
  [Encodable L] [DecidableEq L] [Encodable J] {l n d p : ℕ}
  (test : Formula L (Fin n) → Bool) (B T : J → FractionPair L n)
  (X : Fin l → FractionPair L n) (G : J → Fin d → FractionPair L n)
  (solve : Query L Empty → Bool) (eqs : List (Formula L (Fin d)))
  (F : List (Formula L (Fin p))) (ok : HasPresentation F)

def fractionAccept23 (code : ℕ) : Bool :=
  match Encodable.decode (α := PlanDigits L d p) code with
  | none => false
  | some (k,mapCode,q) =>
    match Encodable.decode (α := SectionDigits J) k with
    | none => false
    | some (e,b,c,s,W,inv,u) =>
      match Encodable.decode (α := Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → L) u with
      | none => false
      | some U => fractionWitness test B T X G e b c s W inv U && syntaxMapGate solve eqs F ok mapCode q

set_option maxHeartbeats 2300000 in
theorem fractionGate_isSome23 (emit : DigitEmit L J l d p) (code : ℕ) :
    (fractionGate test B T X G solve eqs F ok emit code).isSome =
      fractionAccept23 test B T X G solve eqs F ok code := by
  unfold fractionGate fractionAccept23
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
        cases h : (fractionWitness test B T X G e b c s W inv U && syntaxMapGate solve eqs F ok mapCode q) <;> rfl

#print axioms fractionGate_isSome23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
