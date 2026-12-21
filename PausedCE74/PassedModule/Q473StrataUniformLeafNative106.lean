import Q473StrataLeafHeightNative105
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem uniformLeafNative106 {ι : Type*} [Finite ι]
    (O : ι → Type) (T : ι → Type*)
    (occurs : ι → ℕ → Prop)
    (bound : ∀ i, T i → ℕ) (t : ∀ i, T i)
    (ht : ∀ i k, occurs i k → k ≤ bound i (t i))
    (realized : ∀ i k, (Fin k ↪ O i) → occurs i k) :
    ∃ n : ℕ, ∀ i, recursiveRootNative100 n [] (O i) := by
  classical
  letI := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup (fun i => bound i (t i)), ?_⟩
  intro i
  obtain ⟨hf, hc⟩ := countTicketNative101 (occurs i) (bound i) (t i) (ht i) (realized i)
  rw [recursiveRootNative100]
  exact ⟨hf, hc.trans (Finset.le_sup
    (f := fun j => bound j (t j)) (Finset.mem_univ i))⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
