import Mathlib
namespace Cartier473
theorem frameRatio162 {R κ : Type*} [CommRing R] (h : κ → R) (b : R)
    (cert : ∀ j, ∃! u : Rˣ, b = (u : R) * h j) :
    ∃ u : κ → Rˣ, (∀ j, b = (u j : R) * h j) ∧
      (∀ j k, ∀ w : Rˣ, h j = (w : R) * h k ↔ w = (u j)⁻¹ * u k) ∧
      (∀ j k l, (u j)⁻¹ * u l = ((u j)⁻¹ * u k) * ((u k)⁻¹ * u l)) := by
  choose u hu using fun j => (cert j).exists
  refine ⟨u,hu,?_,?_⟩
  · intro j k w
    constructor
    · intro hEq
      have e : u j * w = u k := by
        apply (cert k).unique _ (hu k)
        change b = ((u j : R) * (w : R)) * _
        rw [mul_assoc, ← hEq]
        exact hu j
      rw [← e, inv_mul_cancel_left]
    · intro hw
      have e : u j * w = u k := by rw [hw, mul_inv_cancel_left]
      have hg := hu k
      rw [← e] at hg
      change b = ((u j : R) * (w : R)) * _ at hg
      rw [mul_assoc] at hg
      exact (u j).isUnit.mul_right_cancel ((hu j).symm.trans hg)
  · intro j k l
    rw [mul_assoc, mul_inv_cancel_left]
end Cartier473
