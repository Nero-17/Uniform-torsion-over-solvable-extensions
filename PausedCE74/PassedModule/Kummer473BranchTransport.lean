import Mathlib

namespace Q473.Kummer473

theorem branchMinimalTransport473 {R B : Type} [CommRing R] [CommRing B]
    (f : R →+* B) (x : R) (P : Ideal R)
    (hx : x ∈ P)
    (hmin : ∀ J : Ideal R, J.IsPrime → x ∈ J → J ≤ P → P ≤ J)
    (hc : (P.map f).comap f = P) (hp : (P.map f).IsPrime) :
    (P.map f).IsPrime ∧ f x ∈ P.map f ∧
      ∀ K : Ideal B, K.IsPrime → f x ∈ K → K ≤ P.map f → P.map f ≤ K := by
  refine ⟨hp, Ideal.mem_map_of_mem f hx, ?_⟩
  intro K hk hxk hle
  apply Ideal.map_le_iff_le_comap.mpr
  apply hmin _ (hk.comap f) hxk
  exact (Ideal.comap_mono hle).trans hc.le

theorem branchMapInjective473 {R B ι : Type} [CommRing R] [CommRing B]
    (f : R →+* B) (P : ι → Ideal R) (hi : Function.Injective P)
    (hc : ∀ i, ((P i).map f).comap f = P i) :
    Function.Injective (fun i => (P i).map f) := by
  intro i j h
  apply hi
  exact (hc i).symm.trans ((congrArg (Ideal.comap f) h).trans (hc j))

end Q473.Kummer473
