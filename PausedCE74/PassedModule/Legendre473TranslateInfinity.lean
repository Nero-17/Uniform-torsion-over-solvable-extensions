import Legendre473AddEval
import Legendre473GlueScheme

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

theorem translate_infinity_equation {R : Type*} [CommRing R]
    (u v : R) (hv : v^2 = u*(1-u)*(1-3*u)) :
    (-3*v)^2 = (3*u)*(3*u-1)*(3*u-3) := by
  linear_combination 9*hv

def translateInfinityEval {R : Type} [CommRing R] [Algebra ℚ R]
    (u v : R) (hv : v^2 = u*(1-u)*(1-3*u)) : Chart false →ₐ[ℚ] R :=
  finiteEval (3*u) (-3*v) (translate_infinity_equation u v hv)

def translateInfinityMorphism {R : Type} [CommRing R] [Algebra ℚ R]
    (u v : R) (hv : v^2 = u*(1-u)*(1-3*u)) :=
  Spec.map (CommRingCat.ofHom (translateInfinityEval u v hv).toRingHom) ≫ legendreInl

theorem double_translate_cancel {G : Type*} [AddCommGroup G]
    (p q z : G) (hz : z+z = 0) : (p+z)+(q+z) = p+q := by
  rw [add_add_add_comm, hz, add_zero]

theorem translate_finite_coordinates {K : Type*} [Field K]
    (u v : K) (hu : u ≠ 0) (hv : v^2 = u*(1-u)*(1-3*u)) :
    let m := v/u
    m^2+4-1/u = 3*u ∧ m*(1/u-3*u)-v/u^2 = -3*v := by
  intro m
  dsimp [m]
  constructor
  · field_simp
    linear_combination hv
  · field_simp
    ring

end Q473.Legendre473
