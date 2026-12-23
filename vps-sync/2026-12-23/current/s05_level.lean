import Mathlib

namespace Q473.CE74.Level1285

/-- The exponent is chosen before any abelian variety or degree bound. -/
theorem leastLevel (m : ℕ) (hm : 0 < m) :
    ∃ u : ℕ, 48*m < 3^u ∧ (∀ v : ℕ, 48*m < 3^v → u ≤ v) ∧
      Odd (3^u : ℕ) ∧ 3 ≤ (3^u : ℕ) ∧ 12*(4*m) < 3^u := by
  have ex : ∃ u : ℕ, 48*m < 3^u :=
    pow_unbounded_of_one_lt (48*m) (by decide : (1 : ℕ) < 3)
  let u := Nat.find ex
  have hu : 48*m < 3^u := Nat.find_spec ex
  refine ⟨u, hu, fun v hv => Nat.find_min' ex hv, ?_, ?_, ?_⟩
  · exact (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
  · omega
  · omega

/-- Y a N z denotes the full symplectic fine moduli space relative to z
over Q(z). The two geometric inputs are Brunebarbe 1.6 and effective-level.
The same primitive root and presentation are used throughout. -/
theorem levelApplication {Root Space Subvariety Chart : Type*}
    (Y : ℕ → ℕ → Root → Space) (primitive : ℕ → Root → Prop)
    (positiveGeometric : Space → Subvariety → Prop)
    (generalType : Subvariety → Prop)
    (effectivePresentation : Space → Chart → Prop)
    (brunebarbe : ∀ a N z, 0 < a → primitive N z → 12*a < N →
      ∀ Z, positiveGeometric (Y a N z) Z → generalType Z)
    (effectiveLevel : ∀ a N z, 1 ≤ a → Odd N → 3 ≤ N → primitive N z →
      ∃ c, effectivePresentation (Y a N z) c)
    (m : ℕ) (hm : 0 < m) (roots : ∀ N : ℕ, 3 ≤ N → ∃ z, primitive N z) :
    ∃ (u : ℕ) (z : Root) (c : Chart), 48*m < 3^u ∧
      (∀ v : ℕ, 48*m < 3^v → u ≤ v) ∧ primitive (3^u) z ∧
      effectivePresentation (Y (4*m) (3^u) z) c ∧
      ∀ Z, positiveGeometric (Y (4*m) (3^u) z) Z → generalType Z := by
  obtain ⟨u, hu, hmin, ho, h3, h12⟩ := leastLevel m hm
  obtain ⟨z, hz⟩ := roots _ h3
  obtain ⟨c, hc⟩ := effectiveLevel (4*m) _ z (by omega) ho h3 hz
  exact ⟨u, z, c, hu, hmin, hz, hc, brunebarbe (4*m) (3^u) z (by omega) hz h12⟩

end Q473.CE74.Level1285
