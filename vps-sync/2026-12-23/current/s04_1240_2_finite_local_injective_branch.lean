import Mathlib

namespace Q473.FF1240

theorem finite_local_injective_branch (R B : Type*) [CommRing R] [IsDomain R]
    [IsLocalRing R] [CommRing B] [Algebra R B] [Module.Finite R B]
    (hinj : Function.Injective (algebraMap R B)) :
    ∃ (Q : Ideal B) (hQ : Q.IsPrime),
      Q.comap (algebraMap R B) = IsLocalRing.maximalIdeal R ∧
      Function.Injective (algebraMap R (Localization.AtPrime Q)) ∧
      IsLocalHom (algebraMap R (Localization.AtPrime Q)) := by
  obtain ⟨P, _, hP, eP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (⊥ : Ideal R) (⊥ : Ideal B) (Ideal.comap_bot_of_injective _ hinj).le
  change P.comap (algebraMap R B) = ⊥ at eP
  have le : P.comap (algebraMap R B) ≤ IsLocalRing.maximalIdeal R := by
    rw [eP]
    exact bot_le
  obtain ⟨Q, hPQ, hQ, eQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
    (IsLocalRing.maximalIdeal R) P le
  refine ⟨Q, hQ, eQ, ?_, ?_⟩
  · intro x y h
    have hz : algebraMap R (Localization.AtPrime Q) (x - y) = 0 := by
      rw [map_sub, h, sub_self]
    rw [IsScalarTower.algebraMap_apply R B (Localization.AtPrime Q)] at hz
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl
      (Localization.AtPrime Q) (algebraMap R B (x - y))).mp hz
    have hm : (s : B) * algebraMap R B (x - y) ∈ P := by rw [hs]; exact P.zero_mem
    have hn : (s : B) ∉ P := fun hp => s.property (hPQ hp)
    have ht : x - y ∈ P.comap (algebraMap R B) :=
      (hP.mem_or_mem hm).resolve_left hn
    rw [eP, Ideal.mem_bot] at ht
    exact sub_eq_zero.mp ht
  · constructor
    intro x hx
    by_contra hn
    have hm : x ∈ IsLocalRing.maximalIdeal R := by
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [← eQ] at hm
    rw [IsScalarTower.algebraMap_apply R B (Localization.AtPrime Q)] at hx
    have hu : IsUnit (IsLocalization.mk' (Localization.AtPrime Q)
        (algebraMap R B x) (1 : Q.primeCompl)) := by
      have he := IsLocalization.mk'_spec (Localization.AtPrime Q)
        (algebraMap R B x) (1 : Q.primeCompl)
      simp only [Submonoid.coe_one, map_one, mul_one, one_mul] at he
      rw [he]
      exact hx
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime Q)
      Q (algebraMap R B x) 1).mp hu) hm

end Q473.FF1240
