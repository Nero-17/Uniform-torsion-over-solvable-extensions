import Legendre473ProperProjective
import Mathlib.RingTheory.FiniteType
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial

noncomputable def legendre473_degree_zero_equiv (R : Type u) [CommRing R] :
    R ≃+* ↥(homogeneousSubmodule (Fin 2) R 0) where
  toFun r := ⟨C r, isHomogeneous_C _ _⟩
  invFun p := constantCoeff p.val
  left_inv r := by simp
  right_inv p := by
    apply Subtype.ext
    have hp := p.property
    have hmem : p.val ∈ (1 : Submodule R (MvPolynomial (Fin 2) R)) := by simpa only [homogeneousSubmodule_zero] using hp
    rw [Submodule.mem_one] at hmem
    obtain ⟨r, hr⟩ := hmem
    change C (constantCoeff p.val) = p.val
    rw [← hr, MvPolynomial.algebraMap_eq]
    simp
  map_mul' a b := Subtype.ext (map_mul C a b)
  map_add' a b := Subtype.ext (map_add C a b)

local instance legendre473_degree_zero_finite_type (R : Type u) [CommRing R] :
    Algebra.FiniteType (homogeneousSubmodule (Fin 2) R 0) (MvPolynomial (Fin 2) R) := by
  rw [← RingHom.finiteType_algebraMap]
  apply RingHom.FiniteType.of_comp_finiteType (f := (legendre473_degree_zero_equiv R).toRingHom)
  change (algebraMap R (MvPolynomial (Fin 2) R)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  infer_instance

theorem legendre473_projective_line_proper_full (R : Type u) [CommRing R] :
    IsProper (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) R)) :=
  inferInstance

theorem legendre473_projective_line_to_base (R : Type u) [CommRing R] :
    IsProper (Proj.toSpecZero (homogeneousSubmodule (Fin 2) R) ≫
      Spec.map (legendre473_degree_zero_equiv R).toCommRingCatIso.hom) := by
  infer_instance

theorem legendre473_finite_over_projective_line_proper_full (R : Type u) [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R))
    [IsFinite f] :
    IsProper (f ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) R)) :=
  inferInstance

theorem legendre473_finite_projective_line_to_base (R : Type u) [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Proj (homogeneousSubmodule (Fin 2) R))
    [IsFinite f] :
    IsProper (f ≫ Proj.toSpecZero (homogeneousSubmodule (Fin 2) R) ≫
      Spec.map (legendre473_degree_zero_equiv R).toCommRingCatIso.hom) := by
  infer_instance

end Q473Plus.Effect.RankTables

