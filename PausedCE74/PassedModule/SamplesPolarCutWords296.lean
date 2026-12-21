import SamplesPolarCutPoint295
import SearchRootEquations
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.FiniteProof.Extend19
set_option maxHeartbeats 4000000
theorem polarCutWords296 {K J : Type} [Field K] [Finite J]
    (E : List (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (cutFamily {p | p ∈ E} d).B)
    (hb : (cutFamily {p | p ∈ E} d).valid b) :
    ∃ (a : Fin d → K)
      (e : (cutFamily {p | p ∈ E} d).points b ↪ coefficientFibre {p | p ∈ E} d a),
      ∀ n : ℕ,
        Function.Injective (fun v : Fin n → (cutFamily {p | p ∈ E} d).points b =>
          fun i => (e (v i)).val) ∧
        ∀ v : Fin n → (cutFamily {p | p ∈ E} d).points b,
          (∀ i j, (e (v i)).val = (e (v j)).val ↔ v i = v j) ∧
          ∀ i, satisfies (rootEquations E d) [separableOpen K J d]
            (Sum.elim a (e (v i)).val) := by
  obtain ⟨a, ⟨e⟩⟩ := polarCutPoint295 {p | p ∈ E} d b hb
  refine ⟨a, e, ?_⟩
  intro n
  constructor
  · intro v w h
    funext i
    exact e.injective (Subtype.ext (congrFun h i))
  · intro v
    constructor
    · intro i j
      constructor
      · intro h
        exact e.injective (Subtype.ext h)
      · intro h
        exact congrArg (fun x => (e x).val) h
    · intro i
      exact rootEquations_satisfies E d a (e (v i)).val (e (v i)).property

#print axioms polarCutWords296
end Q473Plus.Effect.Degree
