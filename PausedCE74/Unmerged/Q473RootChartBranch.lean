import Q473Plus.Volume.Branches

namespace Q473Plus.Volume

open TopologicalSpace

/-- The root chart maps its coordinate hyperplane onto the entire local
boundary, including points where several coordinates vanish. -/
theorem rootChart_coordinate_image {Y : Type*} [TopologicalSpace Y]
    (s : Setoid Y) [TopologicalSpace (Quotient s)]
    {k : Type*} [Field k] (t : Y → k) (x : Quotient s → k)
    (n : ℕ) (hn : 0 < n)
    (power : ∀ y, x (Quotient.mk s y) = t y ^ n)
    (hc : Continuous (Quotient.mk s))
    (ht : IsIrreducible {y | t y = 0}) :
    Function.Surjective (Quotient.mk s) ∧
    Quotient.mk s '' {y | t y = 0} = {z | x z = 0} ∧
    IsIrreducible {z | x z = 0} := by
  have onto : Function.Surjective (Quotient.mk s) := by
    intro z
    exact Quotient.exists_rep z
  have eq : Quotient.mk s '' {y | t y = 0} = {z | x z = 0} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      change t y = 0 at hy
      change x (Quotient.mk s y) = 0
      rw [power, hy, zero_pow hn.ne']
    · obtain ⟨y, rfl⟩ := onto z
      intro hz
      change x (Quotient.mk s y) = 0 at hz
      rw [power] at hz
      exact ⟨y, by change t y = 0; by_contra h; exact pow_ne_zero n h hz, rfl⟩
  refine ⟨onto, eq, ?_⟩
  rw [← eq]
  exact ht.image _ hc.continuousOn

/-- A local quotient chart on the boundary separates global components. -/
theorem rootChart_unique_branch {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (s : Setoid Y) [TopologicalSpace (Quotient s)]
    {k : Type*} [Field k] (t : Y → k) (x : Quotient s → k)
    (n : ℕ) (hn : 0 < n)
    (power : ∀ y, x (Quotient.mk s y) = t y ^ n)
    (hc : Continuous (Quotient.mk s))
    (ht : IsIrreducible {y | t y = 0})
    (j : Quotient s → X) (hj : ContinuousOn j {z | x z = 0})
    (ho : IsOpen (j '' {z | x z = 0}))
    {p : X} (hp : p ∈ j '' {z | x z = 0})
    (A B : irreducibleComponents X) (ha : p ∈ A.val) (hb : p ∈ B.val) :
    A = B := by
  have hu := (rootChart_coordinate_image s t x n hn power hc ht).2.2.image j hj
  exact Subtype.ext ((component_eq_of_irreducible_neighbourhood ho hu hp A ha).trans
    (component_eq_of_irreducible_neighbourhood ho hu hp B hb).symm)

end Q473Plus.Volume
