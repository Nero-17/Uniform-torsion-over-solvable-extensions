import Mathlib

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial

theorem local_radical_power {Ω J : Type} [Field Ω] [IsAlgClosed Ω] [Fintype J]
    (T : Ideal (MvPolynomial J Ω))
    (h : ∀ z ∈ zeroLocus Ω T, z ≠ 0 → ∀ f ∈ T.radical,
      ∃ s, eval z s ≠ 0 ∧ s * f ∈ T) :
    ∀ f ∈ T.radical, ∀ j : J, ∃ n : ℕ, X j ^ n * f ∈ T := by
  intro f hf j
  let D : Ideal (MvPolynomial J Ω) := {
    carrier := {s | s * f ∈ T}
    zero_mem' := by simp
    add_mem' := by
      intro s t hs ht
      change (s + t) * f ∈ T
      rw [add_mul]
      exact T.add_mem hs ht
    smul_mem' := by
      intro a s hs
      change (a * s) * f ∈ T
      rw [mul_assoc]
      exact T.mul_mem_left a hs }
  have le : T ≤ D := by
    intro s hs
    change s * f ∈ T
    rw [mul_comm]
    exact T.mul_mem_left f hs
  change X j ∈ D.radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω)]
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  have eq : z = 0 := by
    by_contra ne
    have ht : z ∈ zeroLocus Ω T :=
      mem_zeroLocus_iff.mpr fun p hp => (mem_zeroLocus_iff.mp hz) p (le hp)
    obtain ⟨s, hs, hm⟩ := h z ht ne f hf
    apply hs
    rw [← aeval_eq_eval]
    exact (mem_zeroLocus_iff.mp hz) s hm
  simp [eq]

end Q473Plus.Effect.Atlas.Query

