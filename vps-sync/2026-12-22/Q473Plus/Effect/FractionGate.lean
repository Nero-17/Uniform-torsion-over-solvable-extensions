import Q473Plus.Effect.FractionWitness
import Q473Plus.Effect.SyntaxGateRequest
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
variable {L S J : Type} [Field L] [Field S] [Algebra L S] [Fintype J]
  [Encodable L] [DecidableEq L] [Encodable J] {l n d p : ℕ}
  (test : Formula L (Fin n) → Bool) (B T : J → FractionPair L n)
  (X : Fin l → FractionPair L n) (G : J → Fin d → FractionPair L n)
  (solve : Query L Empty → Bool) (eqs : List (Formula L (Fin d)))
  (F : List (Formula L (Fin p))) (ok : HasPresentation F)

abbrev DigitEmit (L J : Type) (l d p : ℕ) :=
  ∀ (e b c : ℕ), (ℕ × (J → ℕ)) → (J → ℕ × (J → ℕ)) → (J → ℕ) →
    (Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → L) →
    (Fin d → Formula L (Fin p)) → RawRequest

def fractionGate (emit : DigitEmit L J l d p) (code : ℕ) : Option RawRequest := do
  let (k,mapCode,q) ← Encodable.decode (α := PlanDigits L d p) code
  let (e,b,c,s,W,inv,u) ← Encodable.decode (α := SectionDigits J) k
  let U ← Encodable.decode (α := Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → L) u
  if fractionWitness test B T X G e b c s W inv U && syntaxMapGate solve eqs F ok mapCode q
  then some (emit e b c s W inv U mapCode) else none

set_option maxHeartbeats 2300000 in
theorem fractionGate_eq [DecidableEq S] (emit : DigitEmit L J l d p)
    (v : Fin n → S) (hz : ∀ q, test q = true ↔ chartExpression v q = 0)
    (A : J → Subalgebra L S) (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))
    (y : ∀ j, Fin d → A j)
    (hb : ∀ j, representsFraction v (B j) (h j : S))
    (ht : ∀ j, representsFraction v (T j) (t j : S))
    (hx : ∀ i, representsFraction v (X i) (H i).1)
    (hg : ∀ j k, representsFraction v (G j k) (y j k : S))
    (output : SectionWitness A l → (Fin d → Formula L (Fin p)) → RawRequest)
    (he : ∀ e b c s W inv U, emit e b c s W inv U =
      output ⟨e,b,c,readTuple test s v A y,fun j => readTuple test (W j) v A y,
        fun j => chartEnum (K:=L) (y j) (inv j),U⟩) :
    fractionGate test B T X G solve eqs F ok emit =
      syntaxGateRequest A (targetFractionEnum v test) (fun j => chartEnum (K:=L) (y j))
        h t H solve eqs F ok output := by
  funext code
  unfold fractionGate syntaxGateRequest sectionDecode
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
        simp only [Option.bind_some,Option.pure_def,witnessGate,
          fractionWitness_eq test B T X G e b c s W inv U v hz A h t H y hb ht hx hg,
          he e b c s W inv U,readTuple]
        rfl
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
