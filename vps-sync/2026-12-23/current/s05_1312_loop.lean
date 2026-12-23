import Mathlib

namespace Q473.LatticeLoop1312

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def segment (x : V) : Path (0 : V) x where
  toFun t := (t : ℝ) • x
  continuous_toFun := continuous_subtype_val.smul continuous_const
  source' := by simp
  target' := by simp

variable (Λ : AddSubgroup V)

noncomputable def loop (x : Λ) : Path (0 : V ⧸ Λ) 0 where
  toFun t := QuotientAddGroup.mk (segment (x : V) t)
  continuous_toFun := QuotientAddGroup.continuous_mk.comp (segment (x : V)).continuous
  source' := by rw [Path.source]; rfl
  target' := by
    rw [Path.target]
    exact (QuotientAddGroup.eq_zero_iff (x : V)).mpr x.property

theorem lift_and_difference (x : Λ) :
    (∀ t : unitInterval, QuotientAddGroup.mk (segment (x : V) t) = loop Λ x t) ∧
    segment (x : V) 1 - segment (x : V) 0 = (x : V) := by
  exact ⟨fun _ => rfl, by rw [Path.target, Path.source, sub_zero]⟩

end Q473.LatticeLoop1312
