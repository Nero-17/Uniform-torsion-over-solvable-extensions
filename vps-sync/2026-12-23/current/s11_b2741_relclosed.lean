import Mathlib

namespace Q473.CE74

theorem s11_b2741_relclosed (K L : Type*) [Field K] [Field L] [Algebra K L] :
    (∀ x : L, IsAlgebraic (algebraicClosure K L) x ↔ x ∈ algebraicClosure K L) ∧
      algebraicClosure (algebraicClosure K L) L = ⊥ := by
  have h : algebraicClosure (algebraicClosure K L) L = ⊥ :=
    bot_unique fun x hx ↦ IntermediateField.mem_bot.2
      ⟨⟨x, isIntegral_trans x (mem_algebraicClosure_iff'.1 hx)⟩, rfl⟩
  refine ⟨fun x ↦ ?_, h⟩
  rw [← mem_algebraicClosure_iff, h, IntermediateField.mem_bot]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

end Q473.CE74
