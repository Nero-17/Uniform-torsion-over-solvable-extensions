import SamplesPolarCutPoint295
import SearchRootEquations
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.FiniteProof.Extend19
set_option maxHeartbeats 4000000
theorem polarCutReindex301 {K J : Type} [Field K] [Finite J]
    (E : List (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (cutFamily {p | p ∈ E} d).B)
    (hb : (cutFamily {p | p ∈ E} d).valid b) :
    ∃ (a : Fin d → K)
      (e : (cutFamily {p | p ∈ E} d).points b ↪ coefficientFibre {p | p ∈ E} d a),
      ∀ (l m : ℕ) (v : Fin l → (cutFamily {p | p ∈ E} d).points b) (u : Fin m → Fin l),
        Set.range (fun i => (e (v (u i))).val) ⊆ Set.range (fun j => (e (v j)).val) ∧
        (∀ i j, (e (v (u i))).val = (e (v (u j))).val ↔ v (u i) = v (u j)) ∧
        ∀ i, satisfies (rootEquations E d) [separableOpen K J d] (Sum.elim a (e (v (u i))).val) := by
  obtain ⟨a,⟨e⟩⟩ := polarCutPoint295 {p | p ∈ E} d b hb
  refine ⟨a,e,?_⟩
  intro l m v u
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨u i,rfl⟩
  · intro i j
    exact ⟨fun h => e.injective (Subtype.ext h),fun h => congrArg (fun x => (e x).val) h⟩
  · intro i
    exact rootEquations_satisfies E d a _ (e (v (u i))).property

#print axioms polarCutReindex301
end Q473Plus.Effect.Degree
