import CommonWideStrata
import CommonThroughLayers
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

def wideCells : List (EquationCode (baseIndex x ⊕ pointIndex J x)) →
    wideTables J x → List (wideTables J x)
  | [], a => [a]
  | q::qs, a => wideCells qs (a.1,q::a.2.1,a.2.2) ++ wideCells qs (a.1,a.2.1,q::a.2.2)

theorem wideAllCells (qs : List (EquationCode (baseIndex x ⊕ pointIndex J x))) (a : wideTables J x)
    (leaves : ∀ b ∈ wideCells J D (x := x) qs a, Ready (.inr ⟨x,b⟩)) :
    Ready (.inr ⟨x,a⟩) := by
  induction qs generalizing a with
  | nil => exact leaves a (by simp [wideCells])
  | cons q qs ih =>
    apply wideCut F J D cs f N eB eX z P rep (geometricRules proj lift) a q
    · apply ih
      exact fun b hb => leaves b (List.mem_append.mpr (.inl hb))
    · apply ih
      exact fun b hb => leaves b (List.mem_append.mpr (.inr hb))

#print axioms wideAllCells
end Q473Plus.Effect.FiniteProof
