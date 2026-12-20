import SearchLeaf19InsideHit
import CommonScopedReady

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload
variable {I : Type} [DecidableEq I] (J : I → Type) [∀ i, DecidableEq (J i)] [∀ i, Encodable (J i)]
    [∀ i, Finite (J i)] (D : ℕ) {r : I × Fin D → ℕ}
    (e : ∀ x : I × Fin D, J x.1 × Fin (x.2.val+1) ≃ Fin (r x))
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    [DecidableEq (LayerNode J D)] [Encodable (LayerNode J D)]
    {entry : ℕ → Option (LayerNode J D)}
    {cross : LayerNode J D → Instruction (ℕ ⊕ LayerNode J D) → ℕ → Bool}
    {good : ℕ ⊕ LayerNode J D → Prop} {rank : ℕ ⊕ LayerNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ}

def tableZero (x : I × Fin D) (a : LayerTables J x) : Prop :=
  ∀ y : Fin (x.2.val+1) → AlgebraicClosure (F a.1), Ring.KrullDimLE 0
    (MvPolynomial (Option (J x.1 × Fin (x.2.val+1))) (AlgebraicClosure (F a.1)) ⧸
      Ideal.span (fibre_equations
        (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))).prod y))

theorem zeroReady (x : I × Fin D) (a : LayerTables J x)
    (dim : tableZero J D F cs f N x a) :
    Preparation (rootCheck entry (joinedRules J D (insideCheck J D e F cs f N z P rep) cross))
      good rank limit (.inr ⟨x,a⟩) := by
  obtain ⟨d,yes⟩ := insideHit J D e F cs f N z P rep x a dim
  exact Q473Plus.Effect.FiniteProof.scopedLeaf (x := x) (a := a) (m := d) (t := 0) yes

#print axioms zeroReady
end Q473Plus.Effect.FiniteProof.Leaf19
