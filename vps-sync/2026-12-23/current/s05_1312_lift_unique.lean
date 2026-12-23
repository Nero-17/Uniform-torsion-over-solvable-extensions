import Mathlib

namespace Q473.CE74

theorem lift_unique_1312 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : AddSubgroup V) [DiscreteTopology L]
    (f g : V →ₗ[ℝ] V)
    (h : ∀ x, QuotientAddGroup.mk' L (f x) = QuotientAddGroup.mk' L (g x)) :
    f = g := by
  have mem (x : V) : f x - g x ∈ L := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' L (f x - g x) = 0
    rw [map_sub, h, sub_self]
  let d : V → L := fun x => ⟨f x - g x, mem x⟩
  have hc : Continuous d :=
    (f.continuous_of_finiteDimensional.sub g.continuous_of_finiteDimensional).subtype_mk mem
  have hs : (Set.range d).Subsingleton := (isPreconnected_range hc).subsingleton
  apply LinearMap.ext
  intro x
  have e := congrArg Subtype.val (hs (Set.mem_range_self x) (Set.mem_range_self 0))
  change f x - g x = f 0 - g 0 at e
  rw [map_zero, map_zero, sub_self] at e
  exact sub_eq_zero.mp e

end Q473.CE74
