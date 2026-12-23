import Mathlib

namespace Q473.CE74.LevelThree2464

theorem cyclic_reduction {G H : Type*} [Group G] [Group H]
    (modThree : G →* H)
    (torsionFree : ∀ g : G, modThree g = 1 → ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (T : G) (finiteOrder : IsOfFinOrder T) :
    Set.InjOn modThree (Subgroup.zpowers T : Set G) ∧
      orderOf (modThree T) = orderOf T := by
  have kill (g : G) (hg : g ∈ Subgroup.zpowers T) (h : modThree g = 1) : g = 1 := by
    apply torsionFree g h (orderOf T) finiteOrder.orderOf_pos
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow]
  constructor
  · intro a ha b hb hab
    apply div_eq_one.mp
    apply kill _ ((Subgroup.zpowers T).div_mem ha hb)
    rw [map_div]
    exact div_eq_one.mpr hab
  · apply Nat.dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      rw [← map_pow, pow_orderOf_eq_one, map_one]
    · apply orderOf_dvd_of_pow_eq_one
      apply kill _ ((Subgroup.zpowers T).pow_mem (Subgroup.mem_zpowers T) _)
      rw [map_pow, pow_orderOf_eq_one]

end Q473.CE74.LevelThree2464
