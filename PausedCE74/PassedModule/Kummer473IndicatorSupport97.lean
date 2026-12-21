import Kummer473IndicatorRestriction2548
import Kummer473LocalChart
namespace Q473.Kummer473
open Polynomial
open scoped Classical

theorem indicatorSupport97 {A : Type} [CommRing A] [IsDomain A]
    (M : Submonoid A[X]) (hm : ∀ m : M, constantCoeff (m : A[X]) ≠ 0)
    {B : Type} [CommRing B] [IsDomain B] [Algebra A[X] B] [IsLocalization M B]
    (D : Subring B) {ι : Type} (σ : ι → B ≃+* B)
    (hD : ∀ z : B, z ∈ D ↔ ∀ i, σ i z = z)
    (x : D) (e : ℕ) (he : 0 < e) (hx : (x : B) = (algebraMap A[X] B X)^e)
    {R : Type} [CommRing R] (chart : D ≃+* R) (marked : Ideal R → Prop) :
    ∃ P : Ideal D, ∃ E : D,
      (P.comap chart.symm.toRingHom).IsPrime ∧
      chart x ∈ P.comap chart.symm.toRingHom ∧
      Ideal.Quotient.mk (Ideal.span {x}) E =
        (if marked (P.comap chart.symm.toRingHom) then 1 else 0) ∧
      ∀ {T : Type} [CommRing T] (q : D →+* T) (Q : PrimeSpectrum T),
        Ideal.map q (Ideal.span {x}) ≤ Q.asIdeal →
        (Ideal.map q (Ideal.span {x} ⊔ Ideal.span {1-E}) ≤ Q.asIdeal ↔
          marked (P.comap chart.symm.toRingHom)) := by
  obtain ⟨P, hP, E, _, hE, _⟩ := localizedBranchIndicator2548 M hm D σ hD x e he hx
    (fun I => marked (I.comap chart.symm.toRingHom))
  have hp := minimalAcrossChart473 chart x P hP
  refine ⟨P, E, hp.1, hp.2.1, hE, ?_⟩
  intro T inst q Q hQ
  rw [indicatorIdeal2548 x E (marked (P.comap chart.symm.toRingHom)) hE]
  split_ifs with h
  · exact iff_of_true hQ h
  · rw [Ideal.map_top]
    exact iff_of_false (fun ht => Q.isPrime.ne_top (top_unique ht)) h

end Q473.Kummer473
