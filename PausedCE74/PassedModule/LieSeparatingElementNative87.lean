import Mathlib

namespace Q473Plus.Lie.Grid.Model
open IntermediateField
variable {K L E : Type*} [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra K E]

theorem separating_element_native87 [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ a : L, Function.Injective (fun f : L →ₐ[K] E => f a) := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element K L
  refine ⟨a, ?_⟩
  intro f g eq
  change f a = g a at eq
  ext x
  have hx : x ∈ IntermediateField.adjoin K ({a} : Set L) := by rw [ha]; trivial
  apply IntermediateField.adjoin_induction K (motive := fun z _ => f z = g z) _ _ _ _ _ hx
  · rintro y (rfl : y = a)
    exact eq
  · intro y
    rw [f.commutes, g.commutes]
  · intro x y _ _ h k
    rw [map_add, map_add, h, k]
  · intro x _ h
    rw [map_inv₀, map_inv₀, h]
  · intro x y _ _ h k
    rw [map_mul, map_mul, h, k]

#print axioms separating_element_native87
end Q473Plus.Lie.Grid.Model
