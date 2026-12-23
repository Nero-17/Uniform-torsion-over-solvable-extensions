import Mathlib

namespace Q473.CE74.FixedPair1224B

/-- The comparison map takes complex points to geometric points.
On each smooth branch the relative dimension is constant. -/
theorem geometric_purity
    {H C G B : Type*} [TopologicalSpace H] [ConnectedSpace H]
    [TopologicalSpace C] [TopologicalSpace G] [TopologicalSpace B]
    [DiscreteTopology B]
    (period : H → C) (analytic : Continuous period)
    (covers : Function.Surjective period)
    (base : C → G) (comparison : Continuous base)
    (lifts : Function.Surjective base)
    (branch : G → B) (separated : Continuous branch)
    (dimension : B → ℕ) :
    IsConnected (Set.univ : Set C) ∧ IsConnected (Set.univ : Set G) ∧
    ∃ b : B, (∀ x, branch x = b) ∧
      ∀ x, dimension (branch x) = dimension b := by
  have hc : IsConnected (Set.univ : Set C) := by
    rw [← covers.range_eq]
    exact isConnected_range analytic
  have hg : IsConnected (Set.univ : Set G) := by
    rw [← (lifts.comp covers).range_eq]
    exact isConnected_range (comparison.comp analytic)
  have hb : IsConnected (Set.range branch) := by
    simpa only [Set.image_univ] using hg.image branch separated.continuousOn
  obtain ⟨b, h⟩ := hb.nonempty
  have same : ∀ x, branch x = b :=
    fun x => hb.isPreconnected.subsingleton (Set.mem_range_self x) h
  exact ⟨hc, hg, b, same, fun x => congrArg dimension (same x)⟩

end Q473.CE74.FixedPair1224B
#print axioms Q473.CE74.FixedPair1224B.geometric_purity
