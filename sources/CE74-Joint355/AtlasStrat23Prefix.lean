import AtlasStrat22Rows

namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19 Payload Degree SearchProgramRoot Payload.GeometricFamily

theorem wideCells_restrict_sat {I : Type} (J : I → Type) (D : ℕ)
    {x : WidthKey I D} (qs : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (a v : wideTables J x) (hv : v ∈ wideCells J D (x := x) qs a) :
    ∃ E G : List (EquationCode (baseIndex x ⊕ pointIndex J x)),
      v.1 = a.1 ∧
      ∀ (Ω : Type) [Field Ω] (enc : ℕ → Ω) (y : baseIndex x ⊕ pointIndex J x → Ω),
        satisfies (v.2.1.map (decodeEquation enc)) (v.2.2.map (decodeEquation enc)) y ↔
          satisfies (((restrictTable J (D := D) ⟨x,a⟩ E G).2.2.1).map (decodeEquation enc))
            (((restrictTable J (D := D) ⟨x,a⟩ E G).2.2.2).map (decodeEquation enc)) y := by
  obtain ⟨E,G,rfl⟩ := wideCells_prefix_rows J D qs a v hv
  refine ⟨E,G,rfl,?_⟩
  intro Ω inst enc y
  exact rowPrefixSat enc E G a.2.1 a.2.2 y

#print axioms wideCells_restrict_sat
end Q473Plus.Effect.FiniteProof.Project19
