import Q473HilbertAffineDimensionFlag
import AtlasDimensionActual
namespace Q473Plus.Effect.Payload
open TopologicalSpace AlgebraicGeometry CategoryTheory Atlas
set_option backward.isDefEq.respectTransparency false

theorem hilbertTrdegAffineFlag473 {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    (U : X.Opens) [Nonempty U] (au : IsAffineOpen U) {d : ℕ}
    (lower : letI := baseField p
             (d : Cardinal) ≤ Algebra.trdeg K X.functionField) :
    (d : WithBot ℕ∞) ≤ ringKrullDim Γ(X, U) ∧
      ∃ c : Fin (d + 1) → IrreducibleCloseds (U : Scheme), StrictMono c := by
  letI := baseField p
  letI := (baseRing p U).toAlgebra
  obtain ⟨m, du, tu⟩ := affine_open_dimension p U au
  have hd : (d : Cardinal) ≤ m := lower.trans tu.le
  have hm : d ≤ m := by exact_mod_cast hd
  have he : (d : ℕ∞) ≤ (m : ℕ∞) := ENat.natCast_le_natCast.mpr hm
  have hr : (d : WithBot ℕ∞) ≤ ringKrullDim Γ(X, U) := by
    have hu : topologicalKrullDim U = ringKrullDim Γ(X, U) :=
      (IsHomeomorph.topologicalKrullDim_eq _ au.isoSpec.hom.homeomorph.isHomeomorph).trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U))
    rw [← hu, du]
    exact WithBot.coe_le_coe.mpr he
  exact ⟨hr, hilbertAffineDimensionFlag473 _ au.isoSpec hr⟩

#print axioms hilbertTrdegAffineFlag473
end Q473Plus.Effect.Payload
