import SamplesPolarCutPoint295
import SearchRootEquations
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.FiniteProof.Extend19
set_option maxHeartbeats 4000000
theorem polarCutOpen303 {K J : Type} [Field K] [Finite J]
    (E : List (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (cutFamily {p | p ∈ E} d).B)
    (hb : (cutFamily {p | p ∈ E} d).valid b) :
    ∃ (a : Fin d → K)
      (e : (cutFamily {p | p ∈ E} d).points b ↪ coefficientFibre {p | p ∈ E} d a),
      ∀ (l : ℕ) (v : Fin (l+1) → (cutFamily {p | p ∈ E} d).points b),
        MvPolynomial.aeval (Sum.elim a (e (v 0)).val) (separableOpen K J d) ≠ 0 ∧
        ∀ i, satisfies (rootEquations E d) [separableOpen K J d] (Sum.elim a (e (v i)).val) := by
  obtain ⟨a,⟨e⟩⟩ := polarCutPoint295 {p | p ∈ E} d b hb
  exact ⟨a,e,fun _ v => ⟨(e (v 0)).property.1,
    fun i => rootEquations_satisfies E d a _ (e (v i)).property⟩⟩

#print axioms polarCutOpen303
end Q473Plus.Effect.Degree
