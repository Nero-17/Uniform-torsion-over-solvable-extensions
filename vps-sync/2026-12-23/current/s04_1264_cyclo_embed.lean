import Mathlib.NumberTheory.Cyclotomic.Basic

namespace Q473

theorem s04_1264_cyclo_embed {E : Type*} [Field E] [CharZero E]
    {N : ℕ} (hN : 0 < N) {ζ : E} (hζ : IsPrimitiveRoot ζ N) :
    ∃ C : IntermediateField ℚ E, C = IntermediateField.adjoin ℚ {ζ} ∧
      IsCyclotomicExtension {N} ℚ C ∧
      ∃ z : C, IsPrimitiveRoot z N ∧ C.val z = ζ := by
  letI : NeZero N := ⟨hN.ne'⟩
  refine ⟨IntermediateField.adjoin ℚ {ζ}, rfl,
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ,
    ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩, ?_, rfl⟩
  rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
  exact hζ

end Q473
