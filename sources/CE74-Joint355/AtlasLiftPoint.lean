import Q473Plus.Effect.AffineSeparation
import Mathlib.RingTheory.Spectrum.Prime.Basic

namespace Q473Plus.Effect.Atlas

theorem liftPoint_of_comap {K A B : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Algebra.FiniteType K B]
    (f : A →ₐ[K] B) (x : A →ₐ[K] K) (q : PrimeSpectrum B)
    (hq : Ideal.comap f.toRingHom q.asIdeal = RingHom.ker x.toRingHom) :
    ∃ y : B →ₐ[K] K, y.comp f = x := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
  haveI : m.IsMaximal := hm
  obtain ⟨y, hy⟩ := affine_point (K := K) K m
  refine ⟨y, AlgHom.ext fun a => ?_⟩
  have ha : a - algebraMap K A (x a) ∈ Ideal.comap f.toRingHom q.asIdeal := by
    rw [hq, RingHom.mem_ker]
    change x (a - algebraMap K A (x a)) = 0
    rw [map_sub, x.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hb : f (a - algebraMap K A (x a)) ∈ RingHom.ker y.toRingHom := by
    rw [hy]
    exact hle ha
  rw [RingHom.mem_ker] at hb
  change y (f (a - algebraMap K A (x a))) = 0 at hb
  rw [map_sub, f.commutes, map_sub, y.commutes, Algebra.algebraMap_self_apply] at hb
  exact sub_eq_zero.mp hb

end Q473Plus.Effect.Atlas
