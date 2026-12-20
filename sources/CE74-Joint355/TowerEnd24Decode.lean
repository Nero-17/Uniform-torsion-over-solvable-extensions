import SearchExtend19Surj
import HilbertAffineCover

namespace Q473Plus.Effect.FiniteProof
open Extend19 Payload Atlas Payload.GeometricFamily.Ranked.ChildTags

theorem tower24_decode {K I : Type} [Field K] {r : I → ℕ}
    (c : ℕ → K) (hc : Function.Surjective c)
    (A : ∀ i, List (Formula K (Fin (r i)))) :
    ∃ E : ∀ i, List (EquationCode (Fin (r i))),
      (∀ i, (E i).map (decodeEquation c) =
        (A i).map (fun u => u.poly id)) ∧
      ∀ i, {p | p ∈ (E i).map (decodeEquation c)} = hilbertEquations (A i) := by
  have rows (i : I) (ps : List (MvPolynomial (Fin (r i)) K)) :
      ∃ ts : List (EquationCode (Fin (r i))), ts.map (decodeEquation c) = ps := by
    induction ps with
    | nil => exact ⟨[], rfl⟩
    | cons p ps ih =>
      obtain ⟨t, ht⟩ := encodeEquation c hc p
      obtain ⟨ts, hts⟩ := ih
      exact ⟨t :: ts, by rw [List.map_cons, ht, hts]⟩
  choose E hE using fun i => rows i ((A i).map (fun u => u.poly id))
  refine ⟨E, hE, ?_⟩
  intro i
  rw [hE i]
  ext p
  simp only [Set.mem_setOf_eq, List.mem_map, hilbertEquations, Set.mem_image]

#print axioms tower24_decode
end Q473Plus.Effect.FiniteProof
