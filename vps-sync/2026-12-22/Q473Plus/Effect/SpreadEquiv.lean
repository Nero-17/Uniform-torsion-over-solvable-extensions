import Q473Plus.Effect.Capture
import Q473Plus.Effect.KernelDenominator
namespace Q473Plus.Effect.RelativeConstants
variable {A B C T V : Type} [CommRing A] [IsDomain A] [CommRing B] [CommRing C]
    [CommRing T] [CommRing V] [Algebra A B] [Algebra A C] [Algebra A T] [Algebra A V]
    [Algebra B T] [IsScalarTower A B T]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) T]
    [Algebra C V] [IsScalarTower A C V]
    [IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors A)) V]
theorem clear_values (A B T : Type) [CommRing A] [IsDomain A] [CommRing B] [CommRing T]
    [Algebra A B] [Algebra A T] [Algebra B T] [IsScalarTower A B T]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) T] (x : T) :
    ∃ a : A, a ≠ 0 ∧ ∃ b : B, algebraMap A T a * x = algebraMap B T b := by
  obtain ⟨⟨b,⟨_,a,ha,rfl⟩⟩,eq⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) x
  exact ⟨a,nonZeroDivisors.ne_zero ha,b,by rw [mul_comm,IsScalarTower.algebraMap_apply A B T]; exact eq⟩
include B C in
theorem spread_equiv [Algebra.FiniteType A B] [Algebra.FiniteType A C]
    [IsNoetherianRing B] [IsNoetherianRing C] (e : T ≃ₐ[A] V) :
    ∃ a : A, a ≠ 0 ∧ Nonempty (Localization.Away (algebraMap A B a) ≃ₐ[A]
      Localization.Away (algebraMap A C a)) := by
  refine descend_chart (e.toAlgHom.comp (IsScalarTower.toAlgHom A B T))
    (IsScalarTower.toAlgHom A C V) ?_ ?_ (clear_values A C V) ?_
    (Q473Plus.Dominance.uniform_kernel_denominator A C V)
  · intro a ha
    rw [IsScalarTower.algebraMap_apply A C V]
    exact IsLocalization.map_units V (⟨algebraMap A C a,a,mem_nonZeroDivisors_of_ne_zero ha,rfl⟩ :
      Algebra.algebraMapSubmonoid C (nonZeroDivisors A))
  · intro x
    obtain ⟨a,ha,b,hb⟩ := clear_values A B T (e.symm x)
    refine ⟨a,ha,b,?_⟩
    change algebraMap A V a * x = e (algebraMap B T b)
    simpa only [map_mul,e.commutes,e.apply_symm_apply] using congrArg e hb
  · obtain ⟨a,ha,h⟩ := Q473Plus.Dominance.uniform_kernel_denominator A B T
    exact ⟨a,ha,fun x hx => h x (e.injective (hx.trans (map_zero e).symm))⟩
#print axioms spread_equiv
end Q473Plus.Effect.RelativeConstants
