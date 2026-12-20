import SearchEffective23Poly

namespace Q473Plus.Effect.FiniteProof
open Polynomial Payload

theorem vectorCode23_length (v : List ℚ) :
    (vectorCode23 v).length = v.length := by
  simp only [vectorCode23, List.length_map]

theorem vectorCode23_shape (v : List ℚ) :
    fieldShape (vectorCode23 v) = true ↔
      (vectorPoly23 v).Monic ∧ 0 < (vectorPoly23 v).natDegree := by
  rw [fieldShape_spec, vectorDecode23]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.ne_zero, h.2⟩⟩

theorem vectorCode23_minpoly {L : Type} [Field L] [NumberField L] {α : L}
    {v : List ℚ} (h : vectorPoly23 v = minpoly ℚ α) :
    fieldShape (vectorCode23 v) = true ∧
      fieldDegree (vectorCode23 v) = (minpoly ℚ α).natDegree := by
  rw [vectorCode23_shape, fieldDegree_spec, vectorDecode23, h]
  have hi := IsIntegral.of_finite ℚ α
  exact ⟨⟨minpoly.monic hi, minpoly.natDegree_pos hi⟩, rfl⟩

#print axioms vectorCode23_length
#print axioms vectorCode23_shape
#print axioms vectorCode23_minpoly
end Q473Plus.Effect.FiniteProof
