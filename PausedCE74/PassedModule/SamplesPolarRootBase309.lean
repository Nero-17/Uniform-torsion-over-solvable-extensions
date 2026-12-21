import SamplesPolarCutPoint295
import SamplesPolarCutExtension298
import SearchRootEquations

open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.FiniteProof.Extend19

set_option maxHeartbeats 4000000 in
theorem polarRootBase309 {K L J : Type} [Field K] [Field L] [Finite J]
    (E : List (MvPolynomial J K)) (d : ℕ) (f : K →+* L)
    (b : Spec (CommRingCat.of K) ⟶ (cutFamily {p | p ∈ E} d).B)
    (hb : (cutFamily {p | p ∈ E} d).valid b) :
    ∃ a : Fin d → K,
      let solutions := {y : J × Fin d → L //
        satisfies ((rootEquations E d).map (MvPolynomial.map f))
          [MvPolynomial.map f (separableOpen K J d)] (Sum.elim (f ∘ a) y)}
      Nonempty ((cutFamily {p | p ∈ E} d).points b ↪ solutions) ∧
        (Finite solutions → Nat.card ((cutFamily {p | p ∈ E} d).points b) ≤
          Nat.card solutions) := by
  obtain ⟨a, ⟨e⟩⟩ := polarCutPoint295 {p | p ∈ E} d b hb
  refine ⟨a, ?_⟩
  let emb : (cutFamily {p | p ∈ E} d).points b ↪
      {y : J × Fin d → L //
        satisfies ((rootEquations E d).map (MvPolynomial.map f))
          [MvPolynomial.map f (separableOpen K J d)] (Sum.elim (f ∘ a) y)} := {
    toFun := fun x => ⟨f ∘ (e x).val, polarCutExtension298 E d f a (e x).val
      (rootEquations_satisfies E d a (e x).val (e x).property)⟩
    inj' := by
      intro x y h
      apply e.injective
      apply Subtype.ext
      funext i
      exact f.injective (congrFun (congrArg Subtype.val h) i) }
  refine ⟨⟨emb⟩, ?_⟩
  intro h
  exact Nat.card_le_card_of_injective emb emb.injective

#print axioms polarRootBase309
end Q473Plus.Effect.Degree
