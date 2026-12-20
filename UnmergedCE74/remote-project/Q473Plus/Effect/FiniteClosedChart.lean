import Q473Plus.Effect.FiniteBox
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.BoxChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query PrimeSpectrum
variable (K : Type) [Field K] (B : Type) [CommRing B] [Algebra K B] [Algebra.FiniteType K B]

theorem finite_of_finite_spec [Finite (PrimeSpectrum B)] : Module.Finite K B := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  rw [Module.finite_iff_krullDimLE_zero K B, Ring.krullDimLE_zero_iff]
  intro I h
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (⟨I,h⟩ : PrimeSpectrum B)).mp isClosed_singleton


theorem finite_closed_quotient (J : Ideal B) (fin : (zeroLocus (J : Set B)).Finite) :
    Module.Finite K (B ⧸ J) := by
  have h : (Set.range (comap (Ideal.Quotient.mk J))).Finite := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact fin
  have := h.to_subtype
  have : Finite (PrimeSpectrum (B ⧸ J)) :=
    Finite.of_injective _ ((comap_injective_of_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective).codRestrict (s := Set.range (comap (Ideal.Quotient.mk J)))
      (fun p => Set.mem_range_self p))
  exact finite_of_finite_spec K _

variable {R Ω : Type} [Field Ω] [Algebra K Ω]
theorem finite_closed_chart (chart : BoxChart R) (c : R → K)
    (J : Ideal (MvPolynomial (Fin chart.n) K)) (fin : (zeroLocus (J : Set (MvPolynomial (Fin chart.n) K))).Finite)
    (relations : ∀ z : Fin chart.l → Ω, Q473Plus.Effect.Atlas.Query.holds c chart.base z →
      J ≤ Ideal.comap (MvPolynomial.map (algebraMap K Ω))
        (Ideal.span (Set.range fun j => (chart.g j).poly (familyCoeff c z)))) :
    ∃ D, chart.boundedEquations c Ω D := by
  have := finite_closed_quotient K _ J fin
  refine chart.finite_chart c (A := K) (fun i => Ideal.Quotient.mk J (MvPolynomial.X i)) ?_
  intro z hz I
  let v := Ideal.quotientMap I (MvPolynomial.map (algebraMap K Ω)) (relations z hz)
  refine ⟨algebraMap K Ω,v,?_,fun i => ?_⟩
  · intro a
    change Ideal.Quotient.mk I (MvPolynomial.map (algebraMap K Ω) (MvPolynomial.C a)) =
      Ideal.Quotient.mk I (MvPolynomial.C (algebraMap K Ω a))
    rw [MvPolynomial.map_C]
  · change Ideal.Quotient.mk I (MvPolynomial.map (algebraMap K Ω) (MvPolynomial.X i)) = Ideal.Quotient.mk I (MvPolynomial.X i)
    rw [MvPolynomial.map_X]
#print axioms finite_closed_quotient
#print axioms finite_closed_chart
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.BoxChart
