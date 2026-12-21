import SamplesPolarCutWords296
import SamplesPolarCutExtension298

open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.FiniteProof.Extend19

set_option maxHeartbeats 4000000

theorem polarRootWords308 {K L J : Type} [Field K] [Field L] [Finite J]
    (E : List (MvPolynomial J K)) (d : ℕ) (f : K →+* L)
    (b : Spec (CommRingCat.of K) ⟶ (cutFamily {p | p ∈ E} d).B)
    (hb : (cutFamily {p | p ∈ E} d).valid b) :
    ∃ (a : Fin d → K)
      (e : (cutFamily {p | p ∈ E} d).points b ↪ coefficientFibre {p | p ∈ E} d a),
      ∀ n : ℕ,
        Function.Injective (fun v : Fin n → (cutFamily {p | p ∈ E} d).points b =>
          fun i => f ∘ (e (v i)).val) ∧
        ∀ v : Fin n → (cutFamily {p | p ∈ E} d).points b,
          (∀ i j, f ∘ (e (v i)).val = f ∘ (e (v j)).val ↔ v i = v j) ∧
          ∀ i, satisfies ((rootEquations E d).map (MvPolynomial.map f))
            [MvPolynomial.map f (separableOpen K J d)]
            (Sum.elim (f ∘ a) (f ∘ (e (v i)).val)) := by
  obtain ⟨a, e, hw⟩ := polarCutWords296 E d b hb
  refine ⟨a, e, ?_⟩
  intro n
  constructor
  · intro v w h
    apply (hw n).1
    funext i k
    exact f.injective (congrFun (congrFun h i) k)
  · intro v
    obtain ⟨he, hs⟩ := (hw n).2 v
    constructor
    · intro i j
      constructor
      · intro h
        apply (he i j).mp
        funext k
        exact f.injective (congrFun h k)
      · intro h
        rw [h]
    · intro i
      exact polarCutExtension298 E d f a (e (v i)).val (hs i)

#print axioms polarRootWords308
end Q473Plus.Effect.Degree
