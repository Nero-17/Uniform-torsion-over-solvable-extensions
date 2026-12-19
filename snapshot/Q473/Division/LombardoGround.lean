import Q473.Division.LombardoExact
import Q473.Division.LombardoTransport

/-! Specialization of the number-field theorem to the actual fixed fields
in the CM descent argument of Section 7. -/

open Q473.Variety IntermediateField
namespace Q473.Division

theorem lombardoFixed_of_ground (h : LombardoGround) :
    ∃ bound : ℕ → ℕ → ℕ, ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
      LombardoFixed K p bound := by
  obtain ⟨bound, hbound⟩ := lombardo_bounded_degree h
  refine ⟨bound, ?_⟩
  intro K _ _ p _ H hc hf b hb Y hy hCM hroots hpro
  let : NumberField (fixedField H) := NumberField.of_module_finite K (fixedField H)
  exact hbound (fixedField H) b hb Y hy (simpleCMIsogenyClass_of_fixed H Y hCM) p
    (rasmussenTamagawa_of_fixed H Y p hc hroots hpro)

end Q473.Division
