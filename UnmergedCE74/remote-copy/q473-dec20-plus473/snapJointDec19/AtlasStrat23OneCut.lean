import CommonAllCells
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
    (cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool)

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {entry : ℕ → Option (wideNode J D)}
    {good : ℕ ⊕ wideNode J D → Prop} {rank : ℕ ⊕ wideNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ} {x : WidthKey I D}

local notation "Ready" => Preparation (rootCheck entry (wideRules J D
    (wideInsideCheck J D eB eX F cs f N z P rep) cross)) good rank limit

theorem wideCells_oneCut (a : wideTables J x) (q : EquationCode (baseIndex x ⊕ pointIndex J x)) :
    wideCells J D (x := x) [q] a =
      [(a.1,q :: a.2.1,a.2.2),(a.1,a.2.1,q :: a.2.2)] := by
  simp [wideCells]

theorem wideOneCutReady (a : wideTables J x) (q : EquationCode (baseIndex x ⊕ pointIndex J x))
    (d t : ℕ)
    (hit : wideInsideCheck J D eB eX F cs f N z P rep x
      (a.1,a.2.1,q :: a.2.2) (.leaf d) t = true)
    (ok : good (.inr ⟨x,a.1,q :: a.2.1,a.2.2⟩))
    (drop : Prod.Lex (· < ·) (· < ·)
      (rank (.inr ⟨x,a.1,q :: a.2.1,a.2.2⟩)) (rank (.inr ⟨x,a⟩)))
    (ih : ∀ b : wideTables J x, good (.inr ⟨x,b⟩) →
      Prod.Lex (· < ·) (· < ·) (rank (.inr ⟨x,b⟩)) (rank (.inr ⟨x,a⟩)) →
      Ready (.inr ⟨x,b⟩)) : Ready (.inr ⟨x,a⟩) := by
  apply wideCut F J D cs f N eB eX z P rep cross a q
  · exact ih (a.1,q :: a.2.1,a.2.2) ok drop
  · exact wideReadyLeaf (x := x) (a := (a.1,a.2.1,q :: a.2.2)) (m := d) (t := t) hit

#print axioms wideCells_oneCut
#print axioms wideOneCutReady
end Q473Plus.Effect.FiniteProof
