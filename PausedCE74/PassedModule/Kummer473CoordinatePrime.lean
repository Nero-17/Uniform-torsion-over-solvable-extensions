import Kummer473CoordinatePower

namespace Q473.Kummer473
variable {R S : Type} [CommRing R] [CommRing S]

theorem coordinateMinimalPrime (x : R) (P : Ideal R) (hp : P.IsPrime)
    (hr : (Ideal.span {x}).radical = P)
    (Q : Ideal R) (hQ : Q.IsPrime) (hxQ : x ∈ Q)
    (hmin : ∀ J : Ideal R, J.IsPrime → x ∈ J → J ≤ Q → Q ≤ J) : Q = P := by
  have hxP : x ∈ P := by
    rw [← hr]
    change ∃ n : ℕ, x ^ n ∈ Ideal.span ({x} : Set R)
    exact ⟨1, by rw [pow_one]; exact Ideal.subset_span (Set.mem_singleton x)⟩
  have le : P ≤ Q := by
    rw [← hr]
    have hle : Ideal.span {x} ≤ Q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxQ)
    intro a ha
    change ∃ n : ℕ, a ^ n ∈ Ideal.span ({x} : Set R) at ha
    obtain ⟨n, hn⟩ := ha
    exact hQ.mem_of_pow_mem n (hle hn)
  exact le_antisymm (hmin _ hp hxP le) le

theorem coordinatePrimeDivisor (f : R →+* S) (hf : Function.Injective f)
    (x : R) (t : S) (e : ℕ) (he : 0 < e) (hx : f x = t^e)
    (hp : (Ideal.span {t}).IsPrime)
    (hsat : ∀ z : S, f x * z ∈ Set.range f → z ∈ Set.range f)
    (Q : Ideal R) (hQ : Q.IsPrime) (hxQ : x ∈ Q)
    (hmin : ∀ J : Ideal R, J.IsPrime → x ∈ J → J ≤ Q → Q ≤ J) :
    Q = (Ideal.span {t}).comap f :=
  coordinateMinimalPrime x _ (hp.comap f)
    (coordinatePowerRadical f hf x t e he hx hp hsat) Q hQ hxQ hmin

theorem invariantPrimeDivisor [IsDomain S] (A : Subring S)
    {ι : Type} (σ : ι → S ≃+* S) (hA : ∀ z : S, z ∈ A ↔ ∀ i, σ i z = z)
    (x : A) (t : S) (e : ℕ) (he : 0 < e) (hx : (x : S) = t^e)
    (ht : t ≠ 0) (hp : (Ideal.span {t}).IsPrime)
    (Q : Ideal A) (hQ : Q.IsPrime) (hxQ : x ∈ Q)
    (hmin : ∀ J : Ideal A, J.IsPrime → x ∈ J → J ≤ Q → Q ≤ J) :
    Q = (Ideal.span {t}).comap A.subtype :=
  coordinateMinimalPrime x _ (hp.comap A.subtype)
    (coordinateInvariantPower A σ hA x t e he hx ht hp) Q hQ hxQ hmin

end Q473.Kummer473