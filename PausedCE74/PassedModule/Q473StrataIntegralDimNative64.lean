import Q473StrataGoingUpNative62
import Q473StrataNoetherNative62
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open scoped ENat
open MvPolynomial

theorem integralDimNative64 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) (hinj : Function.Injective f) :
    ringKrullDim S = ringKrullDim R := by
  letI : Algebra R S := f.toAlgebra
  apply integralDimOfIncompNative62 f hf hinj
  intro x y hxy he
  apply PrimeSpectrum.ext
  refine le_antisymm hxy ?_
  intro t ht
  by_contra hn
  have hlt : x.asIdeal.under R < y.asIdeal.under R :=
    Ideal.under_lt_under_of_integral_mem_sdiff
      (show x.asIdeal ≤ y.asIdeal from hxy) (x := t) ⟨ht,hn⟩ (hf t)
  exact hlt.ne (congrArg PrimeSpectrum.asIdeal he)

theorem finiteDimNative64 {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (g : MvPolynomial (Fin n) K →ₐ[K] A)
    (hi : Function.Injective g) (hf : g.Finite) : ringKrullDim A = (n : WithBot ℕ∞) := by
  letI := g.toRingHom.toAlgebra
  letI : Module.Finite (MvPolynomial (Fin n) K) A := hf
  have hg : g.toRingHom.IsIntegral := fun a =>
    Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin n) K) a
  rw [integralDimNative64 g.toRingHom hg hi,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add]
  simp

theorem quotientDimNative64 {K σ : Type*} [Field K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) [Nontrivial (MvPolynomial σ K ⧸ I)] :
    ∃ (s : ℕ) (g : MvPolynomial (Fin s) K →ₐ[K] (MvPolynomial σ K ⧸ I)),
      Function.Injective g ∧ g.Finite ∧ ringKrullDim (MvPolynomial σ K ⧸ I) = (s : WithBot ℕ∞) := by
  obtain ⟨s,g,hi,hf,_⟩ := noetherLiftsNative62 I
  exact ⟨s,g,hi,hf,finiteDimNative64 g hi hf⟩

#print axioms quotientDimNative64
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
