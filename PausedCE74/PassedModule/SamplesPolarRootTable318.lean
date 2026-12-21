import SamplesPolarDimTable317
import SearchLeaf19Affine

namespace Q473Plus.Effect.Payload
open MvPolynomial Q473Plus.Effect.Degree Q473Plus.Effect.FiniteProof.Leaf19

theorem polarRootTable318 {K Ω J : Type} [Field K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] [Finite J] (E : List (MvPolynomial J K)) (d : ℕ)
    (dim : Ring.KrullDimLE 0 (MvPolynomial J K ⧸ Ideal.span {q | q ∈ E}))
    (a : Fin d → Ω) :
    let S := fibre_equations (rootEquations E d) (separableOpen K J d) a
    ∃ (n : ℕ) (v : Fin n → MvPolynomial (Option (J × Fin d)) Ω)
      (u : Fin n → Ω) (c : Fin n → Option (J × Fin d) → Fin n → Ω),
      (1 - ∑ i, u i • v i ∈ Ideal.span S) ∧
      ∀ i j, v i * X j - ∑ k, c i j k • v k ∈ Ideal.span S := by
  exact polarDimTable317 _ (affine_root_zero E d dim a)

#print axioms polarRootTable318
end Q473Plus.Effect.Payload
