import Mathlib

namespace Q473.CE74.PeriodLift

variable {T S P : Type*} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup P] [Module ℂ P]

theorem lift_injective (period : T →ₗ[ℂ] P) (etale : S ≃ₗ[ℂ] T)
    (h : Function.Injective period) :
    Function.Injective (period.comp etale.toLinearMap) :=
  h.comp etale.injective

/-- Specialization at the fixed smooth projective pair, with the polarised
variation on the complement of its reduced SNC boundary. The final argument
is the specialized external implication of Brunebarbe–Cadorel 1.1(1).
The project-level application must supply that implication for this pair. -/
theorem big_at_lift {Y Div : Type*} [AddCommGroup Div]
    (boundary : Set Y) (canonical reducedBoundary : Div) (bigCone : Set Div)
    (tangent : Y → Type*) [∀ y, AddCommGroup (tangent y)] [∀ y, Module ℂ (tangent y)]
    (dPeriod : ∀ y : Y, y ∉ boundary → tangent y →ₗ[ℂ] P)
    (original : T →ₗ[ℂ] P) (immersive : Function.Injective original)
    (lift : ∃ (y : Y) (hy : y ∉ boundary) (df : tangent y ≃ₗ[ℂ] T),
      dPeriod y hy = original.comp df.toLinearMap)
    (bc11 : (∃ (y : Y) (hy : y ∉ boundary), Function.Injective (dPeriod y hy)) →
      canonical + reducedBoundary ∈ bigCone) :
    canonical + reducedBoundary ∈ bigCone := by
  obtain ⟨y, hy, df, chain⟩ := lift
  apply bc11
  refine ⟨y, hy, ?_⟩
  rw [chain]
  exact lift_injective original df immersive

end Q473.CE74.PeriodLift
#print axioms Q473.CE74.PeriodLift.big_at_lift