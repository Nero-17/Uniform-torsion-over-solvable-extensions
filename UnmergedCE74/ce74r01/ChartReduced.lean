import Mathlib

namespace Cartier473

/-- A section avoiding every minimal prime is regular on a reduced affine chart. -/
theorem chart_mul_injective_of_avoids_minimalPrimes
    {R : Type*} [CommRing R] [IsReduced R] (s : R)
    (avoids : ∀ q ∈ minimalPrimes R, s ∉ q) :
    Function.Injective (fun t : R => s * t) := by
  intro a b hab
  apply sub_eq_zero.mp
  have hz : s * (a - b) = 0 := (mul_sub _ _ _).trans (sub_eq_zero.mpr hab)
  have hr : a - b ∈ (⊥ : Ideal R).radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    intro p hp
    obtain ⟨h₁, h₂⟩ := hp
    haveI : p.IsPrime := by assumption
    obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le
      (show (⊥ : Ideal R) ≤ p from bot_le)
    apply hle
    exact (hq.1.1.mem_or_mem (hz.symm ▸ q.zero_mem : s * (a - b) ∈ q)).resolve_left
      (avoids q hq)
  obtain ⟨n, hn⟩ := hr
  exact isNilpotent_iff_eq_zero.mp ⟨n, Ideal.mem_bot.mp hn⟩

end Cartier473
