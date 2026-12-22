import Mathlib
namespace Q473Plus.Effect.RelativeConstants
open Algebra
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

theorem generic_standard_smooth [IsDomain B] [FinitePresentation A B]
    (h : Algebra.IsSmoothAt A (⊥ : Ideal B)) :
    ∃ s : B, s ≠ 0 ∧ ∃ n : ℕ, IsStandardSmoothOfRelativeDimension n A (Localization.Away s) := by
  obtain ⟨s,hs,std⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth A (⊥ : Ideal B)
  obtain ⟨ι,σ,_,_,⟨P⟩⟩ := std.out
  exact ⟨s,hs,P.dimension,P.isStandardSmoothOfRelativeDimension rfl⟩

theorem standard_smooth_away (n : ℕ) [IsStandardSmoothOfRelativeDimension n A B] (t : B) :
    IsStandardSmoothOfRelativeDimension n A (Localization.Away t) := by
  have : IsStandardSmoothOfRelativeDimension 0 B (Localization.Away t) :=
    IsStandardSmoothOfRelativeDimension.localization_away t
  simpa only [Nat.zero_add] using
    (IsStandardSmoothOfRelativeDimension.trans (n := n) (m := 0) A B (Localization.Away t))

theorem standard_smooth_away_mul (n : ℕ) (s t : B)
    [IsStandardSmoothOfRelativeDimension n A (Localization.Away s)] :
    IsStandardSmoothOfRelativeDimension n A (Localization.Away (s*t)) := by
  let D := Localization.Away s
  let T := Localization.Away (algebraMap B D t)
  have : IsStandardSmoothOfRelativeDimension n A T :=
    standard_smooth_away A D n (algebraMap B D t)
  have : IsLocalization.Away (s*t) T := IsLocalization.Away.mul' D T s t
  exact IsStandardSmoothOfRelativeDimension.of_algEquiv n
    ((IsLocalization.algEquiv (Submonoid.powers (s*t)) T (Localization.Away (s*t))).restrictScalars A)

#print axioms generic_standard_smooth
#print axioms standard_smooth_away_mul
end Q473Plus.Effect.RelativeConstants
