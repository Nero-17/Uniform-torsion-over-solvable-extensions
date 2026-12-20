import CommonWideCut
import CommonReadyProjection
namespace Q473Plus.Effect.FiniteProof
open Extend19 Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    {proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D))}
    {lift : wideNode J D → ℕ → Option (ℕ × wideNode J D)}

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {entry : ℕ → Option (wideNode J D)}
    {good : ℕ ⊕ wideNode J D → Prop} {rank : ℕ ⊕ wideNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ} {x : WidthKey I D}

local notation "Ready" => Preparation (rootCheck entry (wideRules J D
    (wideInsideCheck J D eB eX F cs f N z P rep) (geometricRules proj lift))) good rank limit

theorem wideClosedSet (ps : List (EquationCode (baseIndex x ⊕ pointIndex J x))) (a : wideTables J x)
    (closed : Ready (.inr ⟨x,a.1,ps.reverse ++ a.2.1,a.2.2⟩))
    (opens : ∀ l p r, ps = l ++ p :: r →
      Ready (.inr ⟨x,a.1,l.reverse ++ a.2.1,p :: a.2.2⟩)) :
    Ready (.inr ⟨x,a⟩) := by
  induction ps generalizing a with
  | nil => simpa using closed
  | cons p ps ih =>
    apply wideCut F J D cs f N eB eX z P rep (geometricRules proj lift) a p
    · apply ih (a.1,p :: a.2.1,a.2.2)
      · simpa using closed
      · intro l q r h
        simpa using opens (p :: l) q r (by simp [h])
    · simpa using opens [] p ps rfl

theorem wideBasicOpen (ps : List (EquationCode (baseIndex x ⊕ pointIndex J x))) (a : wideTables J x)
    (opened : Ready (.inr ⟨x,a.1,a.2.1,ps.reverse ++ a.2.2⟩))
    (zeros : ∀ l p r, ps = l ++ p :: r →
      Ready (.inr ⟨x,a.1,p :: a.2.1,l.reverse ++ a.2.2⟩)) :
    Ready (.inr ⟨x,a⟩) := by
  induction ps generalizing a with
  | nil => simpa using opened
  | cons p ps ih =>
    apply wideCut F J D cs f N eB eX z P rep (geometricRules proj lift) a p
    · simpa using zeros [] p ps rfl
    · apply ih (a.1,a.2.1,p :: a.2.2)
      · simpa using opened
      · intro l q r h
        simpa using zeros (p :: l) q r (by simp [h])
#print axioms wideClosedSet
#print axioms wideBasicOpen
end Q473Plus.Effect.FiniteProof