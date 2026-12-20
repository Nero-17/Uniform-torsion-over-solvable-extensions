import CommonRunCut
import CommonPackedFieldCount
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query
variable {K : Type} [Field K] [Encodable K]
abbrev CutResult (K : Type) := Σ r : ℕ, Query K (Fin r)

def agreesCut (r : ℕ) (q : Query K (Fin r)) (u : Option (CutResult K)) : Bool :=
  decide (Encodable.encode u = Encodable.encode (some (⟨r,q⟩ : CutResult K)))

theorem agreesCut_iff (r : ℕ) (q : Query K (Fin r)) (u : Option (CutResult K)) :
    agreesCut r q u = true ↔ u = some ⟨r,q⟩ := by
  rw [agreesCut,decide_eq_true_eq]
  exact Encodable.encode_injective.eq_iff

theorem receiptOfCut (r : ℕ) (q : Query K (Fin r)) (u : Option (CutResult K))
    (ok : agreesCut r q u = true)
    (sound : ∀ j (p : Query K (Fin j)), u = some ⟨j,p⟩ → ∀ v : Fin j → K,
      ¬ holds id p (algebraMap K (AlgebraicClosure K) ∘ v)) :
    ∃ target exception : Set (Fin r → AlgebraicClosure K),
      (∀ v : Fin r → K, algebraMap K (AlgebraicClosure K) ∘ v ∈ target →
        algebraMap K (AlgebraicClosure K) ∘ v ∈ exception) ∧
      (∀ y, holds id q y → y ∈ target ∧ y ∉ exception) := by
  refine ⟨{y | holds id q y},∅,fun v hv => ?_,fun y hy => ⟨hy,Set.notMem_empty y⟩⟩
  exact (sound r q ((agreesCut_iff _ _ _).mp ok) v hv).elim

#print axioms receiptOfCut
end Q473Plus.Effect.FiniteProof.Project19
