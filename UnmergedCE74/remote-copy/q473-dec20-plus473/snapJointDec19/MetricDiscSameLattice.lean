import MetricDiscInvariant
import Q473Plus.Effect.GeometricTable
namespace Q473Plus.Effect.RankTables
open Module Matrix
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Division Q473.GroupTheory Q473.Rank Q473Plus.Lie.Primes CornerTransport
theorem metric_disc_same_lattice {R S V : Type} [Ring R] [Ring S] [AddCommGroup V]
    [Module R V] {L : Subring R} (e : S ≃+* ↥L) (Λ : AddSubgroup V)
    {n k D : ℕ} (basis : Λ ≃ₗ[ℤ] (Fin n → ℤ)) (b : Basis (Fin k) ℤ S)
    (bound : ∀ c : Basis (Fin (finrank ℤ L.toAddSubgroup)) ℤ L,
      ∃ pres : ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ,
      (Matrix.of fun j l => (matrixAction (integralAction e Λ pres) basis
        (e.symm (c j * c l))).trace).det.natAbs ≤ D) :
    ∃ pres : ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ,
      (Matrix.of fun j l => (matrixAction (integralAction e Λ pres) basis (b j) *
        matrixAction (integralAction e Λ pres) basis (b l)).trace).det.natAbs ≤ D := by
  have hk : finrank ℤ L.toAddSubgroup = k := by
    change finrank ℤ ↥L = k
    simpa using finrank_eq_card_basis (b.map e.toAddEquiv.toIntLinearEquiv)
  have obtainPres : Nonempty (Basis (Fin (finrank ℤ L.toAddSubgroup)) ℤ L) := by
    rw [hk]
    exact ⟨b.map e.toAddEquiv.toIntLinearEquiv⟩
  obtain ⟨c⟩ := obtainPres
  obtain ⟨pres,_⟩ := bound c
  exact ⟨pres, metric_disc_transfer e b (matrixActionRing (integralAction e Λ pres) basis)
    (P := ∀ z : L, ∀ x ∈ Λ, z.val • x ∈ Λ)
    (fun p x => matrixAction (integralAction e Λ p) basis x) (fun _ _ => rfl) bound⟩
#print axioms metric_disc_same_lattice
end Q473Plus.Effect.RankTables
