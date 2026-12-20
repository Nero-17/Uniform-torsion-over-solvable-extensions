import SearchLeaf19Table
import SearchLeaf19Layer
import SearchHitValidFinished

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload
variable {α β ι : Type} [DecidableEq β] [DecidableEq ι] [Encodable β] [Encodable ι]
    {p r : ℕ} (b : β ≃ Fin p) (e : ι ≃ Fin r)
    (eqs neq : α → List (EquationCode (β ⊕ ι)))
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (c : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ) (layer : α → ℕ)
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

def scopedLeaf (a : α) (d : ℕ) : Bool :=
  fieldDecision decideAtlas (z (layer a)) (P (layer a)) (rep (layer a))
    (fibreLeaf 1 (tableQuery (layerCoeff F c f N (layer a)) b e (eqs a) (neq a)) d)

def scopedCheck :=
  layerWithLeaf eqs neq N layer (scopedLeaf b e eqs neq F c f N layer z P rep)

theorem scopedSafe (a : α) (u : Instruction α) (t : ℕ)
    (h : scopedCheck b e eqs neq F c f N layer z P rep a u t = true)
    (k : ℕ) (hk : layerOccurs eqs neq F c f N layer a k) :
    sampleCheck (layerOccurs eqs neq F c f N layer) k u := by
  refine layerWithLeaf_sound eqs neq N layer
    (scopedLeaf b e eqs neq F c f N layer z P rep) F c f ?_ a u t h k hk
  intro x d yes m occ
  have correct : ∀ q, fieldDecision decideAtlas (z (layer x)) (P (layer x)) (rep (layer x)) q = true ↔
      Atlas.Query.holds id q (Empty.elim : Empty → AlgebraicClosure (F (layer x))) :=
    fieldDecision_correct decideAtlas _ _ _ decideAtlas_correct
  exact table_sound (layerCoeff F c f N (layer x)) b e (eqs x) (neq x) _ correct d yes m occ

#print axioms scopedSafe
end Q473Plus.Effect.FiniteProof.Leaf19
