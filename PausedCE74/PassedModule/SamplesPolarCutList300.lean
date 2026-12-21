import SamplesPolarRead265
import SamplesPolarReadLists281
import SamplesPolarCutPoint295
import SearchRootEquations
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.FiniteProof.Extend19
set_option maxHeartbeats 4000000
theorem polarCutList300 {K J : Type} [Field K] [Finite J]
    (E : List (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (cutFamily {p | p ∈ E} d).B)
    (hb : (cutFamily {p | p ∈ E} d).valid b) :
    ∃ (a : Fin d → K)
      (e : (cutFamily {p | p ∈ E} d).points b ↪ coefficientFibre {p | p ∈ E} d a),
      Function.Injective (List.map (fun x => (e x).val)) ∧
      ∀ xs : List ((cutFamily {p | p ∈ E} d).points b),
        (xs.map (fun x => (e x).val)).length = xs.length ∧
        ∀ y ∈ xs.map (fun x => (e x).val),
          satisfies (rootEquations E d) [separableOpen K J d] (Sum.elim a y) := by
  obtain ⟨a,⟨e⟩⟩ := polarCutPoint295 {p | p ∈ E} d b hb
  have inj : Function.Injective (fun x => (e x).val) :=
    fun _ _ h => e.injective (Subtype.ext h)
  obtain ⟨read,hr⟩ := Q473Plus.Effect.Payload.polarRead265_exists _ inj
  refine ⟨a,e,(Q473Plus.Effect.Payload.polarReadLists281 _ read hr).2,?_⟩
  intro xs
  refine ⟨by simp,?_⟩
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact rootEquations_satisfies E d a (e x).val (e x).property

#print axioms polarCutList300
end Q473Plus.Effect.Degree
