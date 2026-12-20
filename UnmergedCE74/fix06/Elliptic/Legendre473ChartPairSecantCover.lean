import Legendre473FinitePairSecantCover

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry Q473.Variety.Legendre473
open scoped TensorProduct

variable {R : Type} [CommRing R] [Algebra ℚ R]

def infinityWeightedImage (f : Chart true →ₐ[ℚ] R) : WeightedPoint R where
  a := 1
  b := f (x true)
  c := f (y true)
  equation := by
    have h : y true ^ 2 = x true * (1 - x true) * (1 - 3 * x true) := by
      apply sub_eq_zero.mp
      simpa only [equation, if_true, map_sub, map_mul, map_pow, map_one,
        map_ofNat, x, y] using chart_equation true
    simpa only [map_pow, map_mul, map_sub, map_one, map_ofNat, mul_one] using congrArg f h

theorem infinityWeightedImage_coprime (f : Chart true →ₐ[ℚ] R) :
    IsCoprime (infinityWeightedImage f).a (infinityWeightedImage f).b := by
  change IsCoprime 1 (f (x true))
  exact ⟨1, 0, by simp⟩

def chartWeightedImage : (b : Bool) → (Chart b →ₐ[ℚ] R) → WeightedPoint R
  | false => finiteWeightedImage
  | true => infinityWeightedImage

theorem chartWeightedImage_coprime (b : Bool) (f : Chart b →ₐ[ℚ] R) :
    IsCoprime (chartWeightedImage b f).a (chartWeightedImage b f).b := by
  cases b
  · exact finiteWeightedImage_coprime f
  · exact infinityWeightedImage_coprime f

def chartPairSecantCover (b c : Bool) :
    (Spec (CommRingCat.of (Chart b ⊗[ℚ] Chart c))).OpenCover :=
  secantSourceCover
    (chartWeightedImage b (R := Chart b ⊗[ℚ] Chart c) Algebra.TensorProduct.includeLeft)
    (chartWeightedImage c (R := Chart b ⊗[ℚ] Chart c) Algebra.TensorProduct.includeRight)
    (chartWeightedImage_coprime b Algebra.TensorProduct.includeLeft)
    (chartWeightedImage_coprime c Algebra.TensorProduct.includeRight)

theorem chartPairSecantCover_finite :
    chartPairSecantCover false false = finitePairSecantCover := rfl

end Q473.Legendre473
