import Mathlib

open Module
namespace Q473Plus.Hilbert

/-- Rational coordinates of the generic finite algebra, allowing no marked points. -/
noncomputable def productFrame {C : Type} (s : Finset C)
    (K : Type) [Field K] (A : C → Type)
    [∀ x, AddCommGroup (A x)] [∀ x, Module K (A x)] [∀ x, Module.Finite K (A x)] :
    (∀ x : ↥s, A x.val) ≃ₗ[K] (Fin (∑ x ∈ s, finrank K (A x)) → K) := by
  classical
  have h : finrank K (∀ x : ↥s, A x.val) = ∑ x ∈ s, finrank K (A x) := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_attach s (fun x => finrank K (A x))
  exact (Module.finBasisOfFinrankEq K _ h).equivFun

end Q473Plus.Hilbert
