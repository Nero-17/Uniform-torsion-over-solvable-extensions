import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem sharedDegreeNative105 {ι : Type*} [Finite ι]
    (ds : ι → List ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ i, ∀ d ∈ ds i, d ≤ M := by
  classical
  letI := Fintype.ofFinite ι
  let bound := fun i => (ds i).toFinset.sup id
  refine ⟨max 1 (Finset.univ.sup bound), le_max_left _ _, ?_⟩
  intro i d hd
  have hi : d ≤ bound i := Finset.le_sup (f := id) (List.mem_toFinset.mpr hd)
  exact hi.trans ((Finset.le_sup (f := bound) (Finset.mem_univ i)).trans (le_max_right _ _))
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
