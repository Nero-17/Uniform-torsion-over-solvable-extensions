import Mathlib

namespace Q473.CE74

open scoped BigOperators

/-- Specialize the entire tuple at one root of the monic quotient.
The two-cochain rows are indexed independently of the Lie basis. -/
theorem whiteLift_specialize {A K ι τ : Type*} [CommRing A] [Field K]
    [Fintype ι] [Fintype τ] [DecidableEq τ]
    (φ : A →+* K) (C : ι → ι → ι → A) (e f H ellCoord u : ι → A)
    (z : A) (D P : τ → τ → A) (Q : τ → ι → A) (E : ι → τ → A)
    (ef : ∀ k, (∑ i, ∑ j, C k i j * e i * f j) = H k)
    (he : ∀ k, (∑ i, ∑ j, C k i j * H i * e j) = 2 * e k)
    (hf : ∀ k, (∑ i, ∑ j, C k i j * H i * f j) = -(2 * f k))
    (chosen : u = e ∨ u = f ∨ u = H)
    (inv : (∑ i, ellCoord i * u i) * z = 1)
    (split : ∀ a b, (∑ j, D a j * P j b) + (∑ i, Q a i * E i b) =
      if a = b then 1 else 0) :
    (∀ k, (∑ i, ∑ j, φ (C k i j) * φ (e i) * φ (f j)) = φ (H k)) ∧
    (∀ k, (∑ i, ∑ j, φ (C k i j) * φ (H i) * φ (e j)) = 2 * φ (e k)) ∧
    (∀ k, (∑ i, ∑ j, φ (C k i j) * φ (H i) * φ (f j)) = -(2 * φ (f k))) ∧
    (∀ a b, (∑ j, φ (D a j) * φ (P j b)) + (∑ i, φ (Q a i) * φ (E i b)) =
      if a = b then 1 else 0) ∧
    (φ ∘ u = φ ∘ e ∨ φ ∘ u = φ ∘ f ∨ φ ∘ u = φ ∘ H) ∧
    (∑ i, φ (ellCoord i) * φ (u i)) * φ z = 1 ∧
    (∑ i, φ (ellCoord i) * φ (u i)) ≠ 0 := by
  have hi : (∑ i, φ (ellCoord i) * φ (u i)) * φ z = 1 := by
    simpa using congrArg φ inv
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun a b => ?_, ?_, hi, ?_⟩
  · simpa using congrArg φ (ef k)
  · simpa [show φ (2 : A) = (2 : K) by simpa only [Nat.cast_ofNat] using (map_natCast φ 2)] using congrArg φ (he k)
  · simpa [show φ (2 : A) = (2 : K) by simpa only [Nat.cast_ofNat] using (map_natCast φ 2)] using congrArg φ (hf k)
  · by_cases h : a = b <;> simpa [h] using congrArg φ (split a b)
  · rcases chosen with h | h | h <;> simp [h]
  · intro h
    simp [h] at hi

end Q473.CE74



