import Mathlib

namespace Q473Plus

theorem atlas_nontrivial_spec {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (f g : R →ₐ[K] K) (hne : f ≠ g) : Nontrivial (PrimeSpectrum R) := by
  let z : PrimeSpectrum K := ⟨⊥, inferInstance⟩
  let p : PrimeSpectrum R := PrimeSpectrum.comap f.toRingHom z
  let q : PrimeSpectrum R := PrimeSpectrum.comap g.toRingHom z
  refine ⟨⟨p, q, ?_⟩⟩
  intro he
  have hk : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom :=
    congrArg (fun z : PrimeSpectrum R => z.asIdeal) he
  apply hne
  apply DFunLike.ext
  intro r
  have hz : r - algebraMap K R (f r) ∈ RingHom.ker f.toRingHom := by
    change f (r - algebraMap K R (f r)) = 0
    rw [map_sub, f.commutes]
    exact sub_self (f r)
  rw [hk] at hz
  change g (r - algebraMap K R (f r)) = 0 at hz
  rw [map_sub, g.commutes, sub_eq_zero] at hz
  exact hz.symm

end Q473Plus
