import Legendre473SecantSourceCover
import Legendre473GlueBase

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry Q473.Variety.Legendre473
open scoped TensorProduct

def finiteWeightedImage {R : Type} [CommRing R] [Algebra ℚ R]
    (f : Chart false →ₐ[ℚ] R) : WeightedPoint R :=
  WeightedPoint.ofFinite (f (x false)) (f (y false)) (by
    have h : y false ^ 2 = x false * (x false - 1) * (x false - 3) := by
      apply sub_eq_zero.mp
      simpa only [equation, Bool.false_eq_true, ↓reduceIte, map_sub, map_mul,
        map_pow, map_one, map_ofNat, x, y] using chart_equation false
    simpa only [map_pow, map_mul, map_sub, map_one, map_ofNat] using congrArg f h)

theorem finiteWeightedImage_coprime {R : Type} [CommRing R] [Algebra ℚ R]
    (f : Chart false →ₐ[ℚ] R) :
    IsCoprime (finiteWeightedImage f).a (finiteWeightedImage f).b := by
  change IsCoprime (f (x false)) 1
  exact ⟨0, 1, by simp⟩

def finitePairLeft : WeightedPoint (Chart false ⊗[ℚ] Chart false) :=
  finiteWeightedImage Algebra.TensorProduct.includeLeft

def finitePairRight : WeightedPoint (Chart false ⊗[ℚ] Chart false) :=
  finiteWeightedImage Algebra.TensorProduct.includeRight

def finiteImageSecantCover {R : Type} [CommRing R] [Algebra ℚ R]
    (p q : Chart false →ₐ[ℚ] R) :
    (Spec (CommRingCat.of R)).OpenCover :=
  secantSourceCover (finiteWeightedImage p) (finiteWeightedImage q)
    (finiteWeightedImage_coprime p) (finiteWeightedImage_coprime q)

def finitePairSecantCover :
    (Spec (CommRingCat.of (Chart false ⊗[ℚ] Chart false))).OpenCover :=
  finiteImageSecantCover (R := Chart false ⊗[ℚ] Chart false)
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight

end Q473.Legendre473
