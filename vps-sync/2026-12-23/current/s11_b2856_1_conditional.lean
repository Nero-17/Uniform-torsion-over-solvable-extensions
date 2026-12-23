import Mathlib

namespace Q473.B2856
open MvPolynomial

variable {K I X : Type*} [Field K] [TopologicalSpace X]

theorem pointsNotDense_closure
    (P : Ideal (MvPolynomial I K)) (primeAt : X → Ideal (MvPolynomial I K))
    (η : X) (hη : primeAt η = P)
    (closed : ∀ f, IsClosed {x | f ∈ primeAt x})
    (points : Set X) (rep : X → I → K)
    (coords : ∀ x ∈ points, rep x ≠ 0 ∧
      ∀ (f : MvPolynomial I K) (d : ℕ), f.IsHomogeneous d →
        (f ∈ primeAt x ↔ eval (rep x) f = 0))
    (vanish : ∃ (f : MvPolynomial I K) (d : ℕ), f.IsHomogeneous d ∧
      f ∉ P ∧ ∀ x ∈ points, rep x ≠ 0 → eval (rep x) f = 0) :
    (∃ f : MvPolynomial I K, f ∉ primeAt η ∧
      ∀ x ∈ points, ∀ a : K, a ≠ 0 →
        (eval (a • rep x) f = 0 ↔ eval (rep x) f = 0)) ∧
      η ∉ closure points ∧ closure points ≠ Set.univ := by
  obtain ⟨f, d, hf, hout, hz⟩ := vanish
  have hgen : f ∉ primeAt η := by rw [hη]; exact hout
  have sub : points ⊆ {x | f ∈ primeAt x} := by
    intro x hx
    exact ((coords x hx).2 f d hf).mpr (hz x hx (coords x hx).1)
  have miss : η ∉ closure points :=
    fun h => hgen (closure_minimal sub (closed f) h)
  refine ⟨⟨f, hgen, ?_⟩, miss, ?_⟩
  · intro x _ a ha
    rw [hf.eval_smul a (rep x), mul_eq_zero, or_iff_right (pow_ne_zero _ ha)]
  · intro h
    apply miss
    rw [h]
    exact Set.mem_univ η

end Q473.B2856
