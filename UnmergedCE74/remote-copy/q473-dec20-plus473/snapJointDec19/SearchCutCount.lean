import SearchProgramCount
import SearchHaltExtract
import Q473Plus.Effect.CutCoefficient
namespace Q473Plus.Effect.FiniteProof
open Degree Payload.GeometricFamily
variable {K I : Type} [Field K] [CharZero K] [Fintype I]
    {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K)) (D : ℕ)
    (leaf : I → ℕ → BranchPath → ℕ → Bool)
    (gate : I → ℕ → BranchPath → ℕ → ℕ → ℕ → Bool)
    (finished : ∀ i e, 1 ≤ e → e ≤ D →
      ∃ h : CanPost (parseCode (pathVerify (leaf i e) (gate i e))) [],
        Degree.familyBound (cutRanked (eqs i) e).family
          (postBound (parseCode (pathVerify (leaf i e) (gate i e))) [] h))

include finished in
theorem searchCutFinished :
    ∃ halt : ∀ i e, 1 ≤ e → e ≤ D →
      CanPost (parseCode (pathVerify (leaf i e) (gate i e))) [],
    ∀ i e (lo : 1 ≤ e) (hi : e ≤ D), Degree.familyBound (cutRanked (eqs i) e).family
      (postBound (parseCode (pathVerify (leaf i e) (gate i e))) [] (halt i e lo hi)) := by
  refine ⟨fun i e lo hi => (finished i e lo hi).elim fun h _ => h,?_⟩
  intro i e lo hi
  exact (finished i e lo hi).elim fun _ bound => bound

include finished in
theorem searchCutCount :
    ∃ halt : ∀ i e, 1 ≤ e → e ≤ D →
      CanPost (parseCode (pathVerify (leaf i e) (gate i e))) [],
    ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
      Module.finrank K L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (eqs i) L) → Y),
      Function.Surjective chart → Finite Y ∧ Nat.card Y ≤
        searchProgramBound (fun _ _ => ([] : BranchPath))
          (fun i e => parseCode (pathVerify (leaf i e) (gate i e))) D halt := by
  obtain ⟨halt,sound⟩ := searchCutFinished eqs D leaf gate finished
  refine ⟨halt,?_⟩
  intro L _ _ _ hd Y chart cover
  exact searchProgramCount (fun _ _ => ([] : BranchPath))
    (fun i e => parseCode (pathVerify (leaf i e) (gate i e))) D halt eqs sound hd chart cover

#print axioms searchCutCount
end Q473Plus.Effect.FiniteProof
