import Mathlib

namespace Q473Plus.Effect.Degree

theorem lefschetz_field {K Ω : Type} [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {n : ℕ} (x : Fin n → Ω) :
    let L := IntermediateField.adjoin K (Set.range x)
    NumberField L ∧ (∃ α : L, IntermediateField.adjoin K {α} = ⊤) ∧
      ∃ y : Fin n → L, ∀ i, (y i : Ω) = x i := by
  intro L
  let : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  let : CharZero Ω := ⟨fun a b h => Nat.cast_injective (R := K) ((algebraMap K Ω).injective (by simpa using h))⟩
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans K L }
  exact ⟨inferInstance, Field.exists_primitive_element K L,
    fun i => ⟨x i,IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩, fun _ => rfl⟩

end Q473Plus.Effect.Degree
