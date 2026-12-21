import Kummer473IndicatorRestriction2548
import Kummer473LocalChart
namespace Q473.Kummer473
open Polynomial
open scoped Classical

theorem indicatorOrder97 {A : Type} [CommRing A] [IsDomain A]
    (M : Submonoid A[X]) (hm : ∀ m : M, constantCoeff (m : A[X]) ≠ 0)
    {B : Type} [CommRing B] [IsDomain B] [Algebra A[X] B] [IsLocalization M B]
    (D : Subring B) {ι : Type} (σ : ι → B ≃+* B)
    (hD : ∀ z : B, z ∈ D ↔ ∀ i, σ i z = z)
    (x : D) (e : ℕ) (he : 0 < e) (hx : (x : B) = (algebraMap A[X] B X)^e)
    (marked : Ideal D → Prop) :
    ∃ P : Ideal D, ∃ E : D, (E ∉ P ↔ marked P) ∧
      ∀ m : ℕ, Ideal.map D.subtype ((Ideal.span {x} ⊔ Ideal.span {1-E}) ^ m) =
        if marked P then (Ideal.span {algebraMap A[X] B X}) ^ (e*m)
        else (⊤ : Ideal B) := by
  obtain ⟨P, _, E, hmark, hE, _⟩ :=
    localizedBranchIndicator2548 M hm D σ hD x e he hx marked
  refine ⟨P, E, hmark, fun m => ?_⟩
  rw [Ideal.map_pow, indicatorRestriction2548 D.subtype x E (marked P) hE]
  by_cases hp : marked P
  · rw [if_pos hp, if_pos hp]
    change (Ideal.span ({(x : B)} : Set B)) ^ m = _
    rw [hx, pow_mul, ← Ideal.span_singleton_pow]
  · rw [if_neg hp, if_neg hp]
    simp

end Q473.Kummer473
