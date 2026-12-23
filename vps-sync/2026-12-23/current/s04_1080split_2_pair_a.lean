import Mathlib

namespace Q473.Projection1080A

-- Divisors are taken modulo rational linear equivalence.
-- Geometric facts used in the paper are exposed as general operations.
structure Geometry (I : Type*) [Fintype I] (D : I → Type*) (P X : Type*)
    [∀ i, AddCommMonoid (D i)] [AddCommMonoid P] [AddCommMonoid X] where
  ample : ∀ i, D i → Prop
  effective : ∀ i, D i → Prop
  ampleProduct : P → Prop
  big : X → Prop
  projection : ∀ i, D i →+ P
  pull : P →+ X
  genericallyFiniteOntoImage : Prop
  product_rule : ∀ a : ∀ i, D i, (∀ i, ample i (a i)) →
    ampleProduct (∑ i, projection i (a i))
  pull_rule : genericallyFiniteOntoImage → ∀ A, ampleProduct A → big (pull A)

variable {I : Type*} [Fintype I] {D : I → Type*} {P X : Type*}
  [∀ i, AddCommMonoid (D i)] [AddCommMonoid P] [AddCommMonoid X]

theorem decompose (G : Geometry I D P X) (K : ∀ i, D i)
    (generalType : ∀ i, ∃ a e : D i, G.ample i a ∧ G.effective i e ∧ K i = a + e)
    (finiteMap : G.genericallyFiniteOntoImage) :
    ∃ (a e : ∀ i, D i) (A : P),
      (∀ i, G.ample i (a i) ∧ G.effective i (e i) ∧ K i = a i + e i) ∧
      A = (∑ i, G.projection i (a i)) ∧ G.ampleProduct A ∧ G.big (G.pull A) ∧
      G.pull (∑ i, G.projection i (K i)) =
        G.pull A + ∑ i, G.pull (G.projection i (e i)) := by
  classical
  choose a e he using generalType
  have ha := G.product_rule a (fun i => (he i).1)
  refine ⟨a, e, _, he, rfl, ha, G.pull_rule finiteMap _ ha, ?_⟩
  have hk : ∀ i, K i = a i + e i := fun i => (he i).2.2
  simp only [hk, map_add, Finset.sum_add_distrib, map_sum]

end Q473.Projection1080A
