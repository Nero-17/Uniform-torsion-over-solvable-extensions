import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.Polynomial

namespace Q473Plus.Lie.Greenberg
open KaehlerDifferential

theorem generic_cotangent_split
    (B K : Type) [CommRing B] [Field K]
    [Algebra ℚ B] [Algebra ℚ K] [Algebra B K]
    [IsScalarTower ℚ B K] [Algebra.FormallySmooth ℚ B]
    [Algebra.EssFiniteType ℚ K]
    (hs : Function.Surjective (algebraMap B K)) :
    ∃ l : TensorProduct B K (KaehlerDifferential ℚ B) →ₗ[B]
        (RingHom.ker (algebraMap B K)).Cotangent,
      l.comp (kerCotangentToTensor ℚ B K) = LinearMap.id := by
  exact (Algebra.FormallySmooth.iff_split_injection
    (R := ℚ) (P := B) (A := K) hs).mp inferInstance

theorem polynomial_differential_coordinates
    {σ : Type} [Fintype σ] (f : MvPolynomial σ ℚ) :
    ∑ i : σ, MvPolynomial.pderiv i f •
      D ℚ (MvPolynomial σ ℚ) (MvPolynomial.X i) =
      D ℚ (MvPolynomial σ ℚ) f := by
  simpa only [mvPolynomialBasis_repr_apply, mvPolynomialBasis_apply]
    using (mvPolynomialBasis ℚ σ).sum_repr (D ℚ (MvPolynomial σ ℚ) f)

end Q473Plus.Lie.Greenberg

