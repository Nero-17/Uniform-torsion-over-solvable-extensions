import Q473Plus.Effect.AtlasOverlap
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I : Type}
abbrev grading (I : Type) := MvPolynomial.homogeneousSubmodule I ℤ
abbrev projective (I : Type) := Proj (grading I)
abbrev coordOpen (i : I) := Proj.basicOpen (grading I) (MvPolynomial.X i)

theorem coord_affine (i : I) : IsAffineOpen (coordOpen i) :=
  Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X ℤ i) (by decide)

theorem coord_cover : iSup (coordOpen (I := I)) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top'
  · exact fun i => ⟨1,MvPolynomial.isHomogeneous_X ℤ i⟩
  · apply top_unique
    intro p hp₀
    clear hp₀
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a,MvPolynomial.isHomogeneous_C _ a⟩ : grading I 0)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

def coordRatio (i j : I) : Γ(projective I,coordOpen j) :=
  Proj.awayToSection (grading I) (MvPolynomial.X j)
    (HomogeneousLocalization.mk ⟨1,⟨MvPolynomial.X i,MvPolynomial.isHomogeneous_X ℤ i⟩,
      ⟨MvPolynomial.X j,MvPolynomial.isHomogeneous_X ℤ j⟩,Submonoid.mem_powers _⟩)
end
end Q473Plus.Effect.Payload
