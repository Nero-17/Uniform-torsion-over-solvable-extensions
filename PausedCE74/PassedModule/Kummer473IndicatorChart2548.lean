import Kummer473IndicatorRestriction2548
import Kummer473LocalChart
namespace Q473.Kummer473
open Polynomial
open scoped Classical

theorem indicatorChart2548 {A : Type} [CommRing A] [IsDomain A]
    (M : Submonoid A[X]) (hm : ∀ m : M, constantCoeff (m : A[X]) ≠ 0)
    {B : Type} [CommRing B] [IsDomain B] [Algebra A[X] B] [IsLocalization M B]
    (D : Subring B) {ι : Type} (σ : ι → B ≃+* B)
    (hD : ∀ z : B, z ∈ D ↔ ∀ i, σ i z = z)
    (x : D) (e : ℕ) (he : 0 < e) (hx : (x : B) = (algebraMap A[X] B X)^e)
    {R : Type} [CommRing R] (chart : D ≃+* R) (marked : Ideal R → Prop) :
    ∃ P : Ideal D, ∃ E : D, (E ∉ P ↔ marked (P.comap chart.symm.toRingHom)) ∧
      ∀ Q : Ideal R, (Q.IsPrime ∧ chart x ∈ Q ∧
        ∀ J : Ideal R, J.IsPrime → chart x ∈ J → J ≤ Q → Q ≤ J) →
        P.comap chart.symm.toRingHom = Q ∧
        ∀ (F : R), Ideal.Quotient.mk (Ideal.span {chart x}) F =
          (if marked Q then 1 else 0) →
          ∀ {T : Type} [CommRing T] (r : R →+* T) (n : ℕ),
            Ideal.map (r.comp chart.toRingHom) ((Ideal.span {x} ⊔ Ideal.span {1 - E}) ^ n) =
              Ideal.map r ((Ideal.span {chart x} ⊔ Ideal.span {1 - F}) ^ n) := by
  obtain ⟨P, hP, E, hmark, hE, _⟩ := localizedBranchIndicator2548 M hm D σ hD x e he hx
    (fun I => marked (I.comap chart.symm.toRingHom))
  refine ⟨P, E, hmark, ?_⟩
  intro Q hQ
  have hu := uniqueAcrossChart473 chart x (localizedCoordinateMinimal473 M hm D σ hD x e he hx).2
  have hPQ := hu.unique (minimalAcrossChart473 chart x P hP) hQ
  refine ⟨hPQ, ?_⟩
  intro F hF T inst r n
  rw [hPQ] at hE
  exact indicatorOverlap2548 (r.comp chart.toRingHom) r x E (chart x) F
    (marked Q) hE hF rfl n

end Q473.Kummer473
