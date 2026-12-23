import Mathlib

namespace Q473.OpenPower568
open scoped QuotientGroup

theorem uniform_power {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : Subgroup G)
    (hU : IsOpen (U : Set G)) :
    ∃ m : ℕ, 0 < m ∧ (∀ g : G, g ^ m ∈ U) ∧
      ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
        (ρ : G →* Module.End K V) (T : Module.End K V),
        (∀ u ∈ U, Commute T (ρ u)) → ∀ g : G, Commute T (ρ g ^ m) := by
  classical
  letI : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  letI : Finite (G ⧸ U) := finite_of_compact_of_discrete
  let m := Nat.card (Equiv.Perm (G ⧸ U))
  have enter (g : G) : g ^ m ∈ U := by
    apply U.normalCore_le
    rw [U.normalCore_eq_ker, MonoidHom.mem_ker, map_pow]
    exact pow_card_eq_one'
  refine ⟨m, Nat.card_pos, enter, ?_⟩
  intro K V _ _ _ ρ T hT g
  rw [← map_pow]
  exact hT _ (enter g)

end Q473.OpenPower568
