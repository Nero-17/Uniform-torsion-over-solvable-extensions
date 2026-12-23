import Mathlib

namespace Q473.CE74

/-- The K-quotient universal property for a stable subgroup gives a
K-defined factor. Surjectivity on geometric points gives the reverse identity. -/
theorem lattice_quotient_factor_s06_17930
    {X Y Γ : Type*} [AddCommGroup X] [AddCommGroup Y]
    (ℓ n : ℕ) (W : AddSubgroup X) (action : Γ → X →+ X)
    (stable : ∀ σ : Γ, ∀ x ∈ W, action σ x ∈ W)
    (torsion : ∀ x ∈ W, (ℓ ^ n) • x = 0)
    (q : X →+ Y) (onto : Function.Surjective q)
    (overKXX : (X →+ X) → Prop) (overKYX : (Y →+ X) → Prop)
    (mulK : overKXX ((ℓ ^ n) • AddMonoidHom.id X))
    (descend : (∀ σ : Γ, ∀ x ∈ W, action σ x ∈ W) →
      ∀ f : X →+ X, overKXX f → (∀ x ∈ W, f x = 0) →
        ∃ g : Y →+ X, overKYX g ∧ ∀ x, g (q x) = f x) :
    ∃ g : Y →+ X, overKYX g ∧
      (∀ x, g (q x) = (ℓ ^ n) • x) ∧
      (∀ y, q (g y) = (ℓ ^ n) • y) := by
  obtain ⟨g, hg, h⟩ := descend stable _ mulK (by
    intro x hx
    simpa using torsion x hx)
  have left : ∀ x, g (q x) = (ℓ ^ n) • x := by
    intro x
    simpa using h x
  refine ⟨g, hg, left, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := onto y
  rw [left, map_nsmul]

end Q473.CE74
