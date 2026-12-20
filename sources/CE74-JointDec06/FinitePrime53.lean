import Mathlib

namespace Q473Plus.Cad

theorem finite_prime_representatives53 {P X : Type*} [Finite P]
    (R : P → X → X → Prop) (hR : ∀ p, Equivalence (R p))
    (s : P → Set X) (hs : ∀ p, (s p).Finite)
    (cover : ∀ p x, ∃ y ∈ s p, R p x y) :
    ∃ t : Set X, t.Finite ∧ ∀ x, ∃ y ∈ t, ∀ p, R p x y := by
  classical
  letI : ∀ p, Fintype (s p) := fun p => (hs p).fintype
  letI := Fintype.ofFinite P
  have h : ∀ x : X, ∀ p : P, ∃ y : s p, R p x y.val := by
    intro x p
    obtain ⟨y, hy, hxy⟩ := cover p x
    exact ⟨⟨y, hy⟩, hxy⟩
  choose f hf using h
  let g : Set.range f → X := fun z => Classical.choose z.property
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  intro x
  let z : Set.range f := ⟨f x, x, rfl⟩
  have he : f (g z) = f x := Classical.choose_spec z.property
  refine ⟨g z, ⟨z, rfl⟩, ?_⟩
  intro p
  have hy := hf (g z) p
  rw [he] at hy
  exact (hR p).trans (hf x p) ((hR p).symm hy)

end Q473Plus.Cad
