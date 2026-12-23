import Mathlib

namespace Q473Plus.Exact.Split2070

variable {R K : Type*} [CommRing R] [Field K]

theorem noInput (I : Ideal R) (x : R →+* K) (hx : ∀ g ∈ I, x g = 0)
    (f : R) (hf : f ∈ I) (v : K → WithTop ℕ) (hv : v 0 = ⊤) (t : ℕ) :
    ¬ v (x f) ≤ (t : WithTop ℕ) := by
  rw [hx f hf, hv]
  simp

theorem split (I : Ideal R) (a b f : R) (hab : a * b ∈ I)
    (x : R →+* K) (hx : ∀ g ∈ I, x g = 0)
    (v : K → WithTop ℕ) (t ca cb : ℕ) (hf : v (x f) ≤ (t : WithTop ℕ))
    (witness : ℕ → Prop)
    (left : x a = 0 → v (x f) ≤ (t : WithTop ℕ) →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ ca * (t + 1) ∧ witness s)
    (right : x b = 0 → v (x f) ≤ (t : WithTop ℕ) →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ cb * (t + 1) ∧ witness s) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ max ca cb * (t + 1) ∧ witness s := by
  have h := hx (a * b) hab
  rw [map_mul] at h
  rcases mul_eq_zero.mp h with ha | hb
  · obtain ⟨s, hs, hu, hw⟩ := left ha hf
    exact ⟨s, hs, hu.trans (Nat.mul_le_mul_right _ (le_max_left ca cb)), hw⟩
  · obtain ⟨s, hs, hu, hw⟩ := right hb hf
    exact ⟨s, hs, hu.trans (Nat.mul_le_mul_right _ (le_max_right ca cb)), hw⟩

end Q473Plus.Exact.Split2070
