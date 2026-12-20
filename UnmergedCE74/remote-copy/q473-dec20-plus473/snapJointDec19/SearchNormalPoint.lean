import Mathlib

namespace Q473Plus.Dominance
open Polynomial

theorem normal_point_closed {K A E : Type} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [IsIntegrallyClosed A] [Field E] [Algebra K E] [Algebra A E]
    [IsScalarTower K A E] [IsFractionRing A E] (p : A →ₐ[K] K)
    (x : E) (hx : IsAlgebraic K x) : x ∈ Set.range (algebraMap K E) := by
  have hi : IsIntegral K x := hx.isIntegral
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral A x from hi.tower_top)
  have vanish : aeval a (minpoly K x) = 0 := by
    apply IsFractionRing.injective A E
    rw [map_zero]
    change (IsScalarTower.toAlgHom K A E) (aeval a (minpoly K x)) = 0
    rw [← Polynomial.aeval_algHom_apply]
    change aeval (algebraMap A E a) (minpoly K x) = 0
    rw [ha, minpoly.aeval]
  have root : aeval (p a) (minpoly K x) = 0 := by
    rw [Polynomial.aeval_algHom_apply, vanish, map_zero]
  have eq : minpoly K x = minpoly K (p a) :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) root (minpoly.monic hi)
  have h := minpoly.aeval K x
  have lin : X - C (p a) = minpoly K (p a) :=
    minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C _) (by simp) (monic_X_sub_C _)
  rw [eq, ← lin, map_sub, aeval_X, aeval_C] at h
  exact ⟨p a, (sub_eq_zero.mp h).symm⟩

#print axioms normal_point_closed
end Q473Plus.Dominance

