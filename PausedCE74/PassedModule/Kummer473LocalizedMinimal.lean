import Kummer473LocalizedVariable
import Kummer473CoordinatePrime

namespace Q473.Kummer473
open Polynomial

theorem localizedCoordinateMinimal473 {A : Type} [CommRing A] [IsDomain A]
    (M : Submonoid A[X]) (hm : ∀ m : M, constantCoeff (m : A[X]) ≠ 0)
    {B : Type} [CommRing B] [IsDomain B] [Algebra A[X] B] [IsLocalization M B]
    (D : Subring B) {ι : Type} (σ : ι → B ≃+* B)
    (hD : ∀ z : B, z ∈ D ↔ ∀ i, σ i z = z)
    (x : D) (e : ℕ) (he : 0 < e) (hx : (x : B) = (algebraMap A[X] B X)^e) :
    (Ideal.span {algebraMap A[X] B X}).comap (algebraMap A[X] B) =
        Ideal.span {(X : A[X])} ∧
    ∃! Q : Ideal D, Q.IsPrime ∧ x ∈ Q ∧
      ∀ J : Ideal D, J.IsPrime → x ∈ J → J ≤ Q → Q ≤ J := by
  obtain ⟨hp, hc, _⟩ := localizedVariable473 M hm B
  have ht : algebraMap A[X] B X ≠ 0 := by
    intro h
    obtain ⟨m, hmX⟩ := (IsLocalization.map_eq_zero_iff M B X).mp h
    have hm0 : (m : A[X]) ≠ 0 := by
      intro hz
      exact hm m (by rw [hz, map_zero])
    exact (mul_ne_zero hm0 Polynomial.X_ne_zero) hmX
  have hr := coordinateInvariantPower D σ hD x _ e he hx ht hp
  have hprime := hp.comap D.subtype
  refine ⟨hc, _, ⟨hprime, ?_, ?_⟩, ?_⟩
  · rw [← hr]
    exact ⟨1, by rw [pow_one]; exact Ideal.subset_span (Set.mem_singleton x)⟩
  · intro J hj hxj _
    rw [← hr]
    have le : Ideal.span {x} ≤ J := by
      apply Ideal.span_le.mpr
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact hxj
    intro z hz
    obtain ⟨n, hn⟩ := hz
    exact hj.mem_of_pow_mem n (le hn)
  · rintro Q ⟨hq, hxq, hmin⟩
    exact coordinateMinimalPrime x _ hprime hr Q hq hxq hmin

end Q473.Kummer473