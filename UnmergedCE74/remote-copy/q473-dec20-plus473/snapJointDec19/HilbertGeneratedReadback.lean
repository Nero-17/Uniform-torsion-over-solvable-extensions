import HilbertCanonicalRecover
import HilbertCanonicalEntry
import HilbertCutGenerators
namespace Q473Plus.Effect.Payload.HilbertBoundedCode.EvaluationList
variable {L I : Type} [Field L] {arity : I → Type} {n r : ℕ} (E : EvaluationList L I arity n r)

theorem generated_readback (S : ∀ i, Set (arity i → Fin r → L))
    {G : Fin n → Type} (f : ∀ j, G j → (arity (E.component j) → Fin r → L) → L)
    (zero : ∀ j x, x ∈ S (E.component j) ↔ ∀ g, f j g x = 0)
    (span : ∀ j g, f j g ∈ Submodule.span L (Set.range (E.eval j))) :
    (∃! x, E.table.reads S x) ∧
    ∀ j, ∃ a : Fin (E.width j) → ↥(E.pivots j (S (E.component j))) → L,
      {x | ∀ i, E.eval j i x =
        ∑ k : ↥(E.pivots j (S (E.component j))), a i k * E.eval j k.val x} =
        S (E.component j) := by
  refine ⟨E.unique_read S, fun j => E.recover j _ ?_⟩
  exact cut_of_generators (E.eval j) (f j) _ (zero j) (span j)

#print axioms generated_readback
end Q473Plus.Effect.Payload.HilbertBoundedCode.EvaluationList
