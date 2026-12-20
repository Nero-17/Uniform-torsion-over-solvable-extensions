import NumericElim
import Q473Plus.Effect.FiniteClosedChart

namespace Q473Plus.Effect.Payload
open GeometricFamily.Ranked.BoxChart

theorem numericEliminants {K J : Type} [Field K]
    (A : Set (MvPolynomial J K))
    [Module.Finite K (MvPolynomial J K ⧸ Ideal.span A)] :
    ∃ p : J → Polynomial K, (∀ k, p k ≠ 0) ∧
      ∀ k, Polynomial.aeval (MvPolynomial.X k : MvPolynomial J K) (p k) ∈ Ideal.span A := by
  let q := Ideal.Quotient.mkₐ K (Ideal.span A)
  let y := fun k : J => q (MvPolynomial.X k)
  refine ⟨fun k => minpoly K (y k),fun k => minpoly.ne_zero (IsIntegral.of_finite K (y k)),?_⟩
  intro k
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  change q (Polynomial.aeval (MvPolynomial.X k) (minpoly K (y k))) = 0
  rw [← Polynomial.aeval_algHom_apply]
  exact minpoly.aeval K (y k)

theorem numericFiniteEliminants {K J X : Type} [Field K] [Finite J]
    (Z : Set X) (fin : Z.Finite) (A : Set (MvPolynomial J K))
    (map : ↥(PrimeSpectrum.zeroLocus (Ideal.span A : Set (MvPolynomial J K))) → Z)
    (inj : Function.Injective map) :
    ∃ p : J → Polynomial K, (∀ k, p k ≠ 0) ∧
      ∀ k, Polynomial.aeval (MvPolynomial.X k : MvPolynomial J K) (p k) ∈ Ideal.span A := by
  haveI : Finite ↥Z := fin.to_subtype
  have hf := Finite.of_injective map inj
  have hz : (PrimeSpectrum.zeroLocus (Ideal.span A : Set (MvPolynomial J K))).Finite :=
    Set.finite_coe_iff.mp hf
  haveI := finite_closed_quotient K _ (Ideal.span A) hz
  exact numericEliminants A

end Q473Plus.Effect.Payload
