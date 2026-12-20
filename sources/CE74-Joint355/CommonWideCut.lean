import SearchLeaf19Wide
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

theorem wideBaseChange (a : wideTables J x)
    (fits : supportBound (a.2.1 ++ a.2.2) ≤ N a.1)
    (child : Ready (.inr ⟨x,a.1+1,a.2⟩)) : Ready (.inr ⟨x,a⟩) := by
  letI := Encodable.ofEquiv _ (eB x)
  letI := Encodable.ofEquiv _ (eX x)
  letI : DecidableEq (baseIndex x) := fun i j => decidable_of_iff (eB x i = eB x j)
    (eB x).injective.eq_iff
  letI : DecidableEq (pointIndex J x) := fun i j => decidable_of_iff (eX x i = eX x j)
    (eX x).injective.eq_iff
  obtain ⟨t,ht⟩ := extendHit (fun y : wideTables J x => y.2.1) (fun y => y.2.2)
    N Prod.fst a (a.1+1,a.2) (.inr ⟨rfl,fits⟩) rfl rfl
  exact wideReadyExtend (t := t) ht child

theorem wideCut (a : wideTables J x) (p : EquationCode (baseIndex x ⊕ pointIndex J x))
    (closed : Ready (.inr ⟨x,a.1,p :: a.2.1,a.2.2⟩))
    (opened : Ready (.inr ⟨x,a.1,a.2.1,p :: a.2.2⟩)) : Ready (.inr ⟨x,a⟩) := by
  letI := Encodable.ofEquiv _ (eB x)
  letI := Encodable.ofEquiv _ (eX x)
  letI : DecidableEq (baseIndex x) := fun i j => decidable_of_iff (eB x i = eB x j)
    (eB x).injective.eq_iff
  letI : DecidableEq (pointIndex J x) := fun i j => decidable_of_iff (eX x i = eX x j)
    (eX x).injective.eq_iff
  obtain ⟨t,ht⟩ := splitHit (fun y : wideTables J x => y.2.1) (fun y => y.2.2)
    N Prod.fst a (a.1,p :: a.2.1,a.2.2) (a.1,a.2.1,p :: a.2.2) p rfl rfl rfl rfl rfl rfl
  exact wideReadySplit (t := t) ht closed opened
#print axioms wideBaseChange
#print axioms wideCut
end Q473Plus.Effect.FiniteProof