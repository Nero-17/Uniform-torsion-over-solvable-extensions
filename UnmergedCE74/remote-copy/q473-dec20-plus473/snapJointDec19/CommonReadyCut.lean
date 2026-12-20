import CommonCheckedLayer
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

theorem readyBaseChange (a : LayerTables J x)
    (fits : supportBound (a.2.1 ++ a.2.2) ≤ N a.1)
    (child : Ready (.inr ⟨x,a.1+1,a.2⟩)) : Ready (.inr ⟨x,a⟩) := by
  obtain ⟨t,ht⟩ := extendHit (fun y : LayerTables J x => y.2.1) (fun y => y.2.2)
    N Prod.fst a (a.1+1,a.2) (.inr ⟨rfl,fits⟩) rfl rfl
  exact scopedExtend (t := t) ht child

theorem readyCut (a : LayerTables J x) (p : EquationCode (RootWidth J x))
    (closed : Ready (.inr ⟨x,a.1,p :: a.2.1,a.2.2⟩))
    (opened : Ready (.inr ⟨x,a.1,a.2.1,p :: a.2.2⟩)) : Ready (.inr ⟨x,a⟩) := by
  obtain ⟨t,ht⟩ := splitHit (fun y : LayerTables J x => y.2.1) (fun y => y.2.2)
    N Prod.fst a (a.1,p :: a.2.1,a.2.2) (a.1,a.2.1,p :: a.2.2) p rfl rfl rfl rfl rfl rfl
  exact scopedSplit (t := t) ht closed opened
#print axioms readyBaseChange
#print axioms readyCut
end Q473Plus.Effect.FiniteProof