import CommonReadyCut
namespace Q473Plus.Effect.FiniteProof
open Extend19 Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {r : I × Fin D → ℕ}
    (e : ∀ x : I × Fin D, J x.1 × Fin (x.2.val+1) ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (cross : LayerNode J D → Instruction (ℕ ⊕ LayerNode J D) → ℕ → Bool)

    [DecidableEq (LayerNode J D)] [Encodable (LayerNode J D)]
    {entry : ℕ → Option (LayerNode J D)}
    {good : ℕ ⊕ LayerNode J D → Prop} {rank : ℕ ⊕ LayerNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ} {x : I × Fin D}

local notation "Ready" => Preparation (rootCheck entry (joinedRules J D
    (insideCheck J D e F cs f N z P rep) cross)) good rank limit

theorem readyClosedSet (ps : List (EquationCode (RootWidth J x))) (a : LayerTables J x)
    (closed : Ready (.inr ⟨x,a.1,ps.reverse ++ a.2.1,a.2.2⟩))
    (opens : ∀ l p r, ps = l ++ p :: r →
      Ready (.inr ⟨x,a.1,l.reverse ++ a.2.1,p :: a.2.2⟩)) :
    Ready (.inr ⟨x,a⟩) := by
  induction ps generalizing a with
  | nil => simpa using closed
  | cons p ps ih =>
    apply readyCut F J D cs f N e z P rep cross a p
    · apply ih (a.1,p :: a.2.1,a.2.2)
      · simpa using closed
      · intro l q r h
        simpa using opens (p :: l) q r (by simp [h])
    · simpa using opens [] p ps rfl

theorem readyBasicOpen (ps : List (EquationCode (RootWidth J x))) (a : LayerTables J x)
    (opened : Ready (.inr ⟨x,a.1,a.2.1,ps.reverse ++ a.2.2⟩))
    (zeros : ∀ l p r, ps = l ++ p :: r →
      Ready (.inr ⟨x,a.1,p :: a.2.1,l.reverse ++ a.2.2⟩)) :
    Ready (.inr ⟨x,a⟩) := by
  induction ps generalizing a with
  | nil => simpa using opened
  | cons p ps ih =>
    apply readyCut F J D cs f N e z P rep cross a p
    · simpa using zeros [] p ps rfl
    · apply ih (a.1,a.2.1,p :: a.2.2)
      · simpa using opened
      · intro l q r h
        simpa using zeros (p :: l) q r (by simp [h])
#print axioms readyClosedSet
#print axioms readyBasicOpen
end Q473Plus.Effect.FiniteProof