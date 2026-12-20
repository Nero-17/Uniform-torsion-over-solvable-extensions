import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Effect.RankTables

universe u

variable {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [Algebra.FiniteType (𝒜 0) A]

theorem legendre473_proj_proper :
    IsProper (Proj.toSpecZero 𝒜) := inferInstance

theorem legendre473_finite_over_proj_proper
    {X S : Scheme.{u}} (f : X ⟶ Proj 𝒜) [IsFinite f]
    (e : Spec (CommRingCat.of (𝒜 0)) ≅ S) :
    IsProper (f ≫ Proj.toSpecZero 𝒜 ≫ e.hom) := by
  infer_instance

attribute [local instance] MvPolynomial.gradedAlgebra

theorem legendre473_projective_line_proper (R : Type u) [CommRing R]
    [Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin 2) R 0)
      (MvPolynomial (Fin 2) R)] :
    IsProper (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) R)) :=
  inferInstance

theorem legendre473_finite_over_projective_line_proper (R : Type u) [CommRing R]
    [Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin 2) R 0)
      (MvPolynomial (Fin 2) R)]
    {X : Scheme.{u}} (f : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R))
    [IsFinite f] :
    IsProper (f ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) R)) :=
  inferInstance

end Q473Plus.Effect.RankTables
