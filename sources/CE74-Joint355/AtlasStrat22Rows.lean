import CommonAllCells
import SearchProject21Restriction

namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19 Payload Degree SearchProgramRoot Payload.GeometricFamily

theorem wideCells_prefix_rows {I : Type} (J : I → Type) (D : ℕ)
    {x : WidthKey I D} (qs : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (a v : wideTables J x) (hv : v ∈ wideCells J D (x := x) qs a) :
    ∃ E G : List (EquationCode (baseIndex x ⊕ pointIndex J x)),
      v = (a.1, E ++ a.2.1, G ++ a.2.2) := by
  induction qs generalizing a with
  | nil =>
    have h : v = a := by simpa [wideCells] using hv
    exact ⟨[],[],by simpa using h⟩
  | cons q qs ih =>
    rw [wideCells, List.mem_append] at hv
    rcases hv with h | h
    · obtain ⟨E,G,he⟩ := ih (a.1,q::a.2.1,a.2.2) h
      exact ⟨E ++ [q], G, by simpa [List.append_assoc] using he⟩
    · obtain ⟨E,G,he⟩ := ih (a.1,a.2.1,q::a.2.2) h
      exact ⟨E, G ++ [q], by simpa [List.append_assoc] using he⟩

theorem rowPrefixSat {ι K : Type} [Field K] (enc : ℕ → K)
    (E G A B : List (EquationCode ι)) (x : ι → K) :
    satisfies ((E ++ A).map (decodeEquation enc)) ((G ++ B).map (decodeEquation enc)) x ↔
      satisfies ((A ++ E).map (decodeEquation enc)) ((B ++ G).map (decodeEquation enc)) x := by
  simp only [List.map_append,rowAppendSat]
  exact and_comm

#print axioms wideCells_prefix_rows
#print axioms rowPrefixSat
end Q473Plus.Effect.FiniteProof.Project19
