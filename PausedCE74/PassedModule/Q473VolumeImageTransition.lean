import Q473VolumeThickJump
namespace Q473Plus.Cad

variable {A P N : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup N] [Module ℂ N]
    (prev : A →ₗ[ℂ] P) (next : A →ₗ[ℂ] N)
    (h : LinearMap.ker next ≤ LinearMap.ker prev)

include h in
theorem volumeImageDescend {a b : A} (he : next a = next b) :
    prev.rangeRestrict a = prev.rangeRestrict b := by
  apply Subtype.ext
  change prev a = prev b
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply LinearMap.mem_ker.mp
  apply h
  rw [LinearMap.mem_ker, map_sub, he, sub_self]

noncomputable def volumeImageTransition
    (hk : LinearMap.ker next ≤ LinearMap.ker prev) :
    LinearMap.range next →ₗ[ℂ] LinearMap.range prev where
  toFun b := prev.rangeRestrict (Classical.choose b.property)
  map_add' a b := by
    rw [← map_add]
    apply volumeImageDescend prev next hk
    rw [map_add, Classical.choose_spec a.property, Classical.choose_spec b.property,
      Classical.choose_spec (a+b).property]
    rfl
  map_smul' r b := by
    change prev.rangeRestrict (Classical.choose (r • b).property) =
      r • prev.rangeRestrict (Classical.choose b.property)
    rw [← map_smul]
    apply volumeImageDescend prev next hk
    rw [map_smul, Classical.choose_spec b.property, Classical.choose_spec (r • b).property]
    rfl

theorem volumeImageTransition_comm (a : A) :
    volumeImageTransition prev next h (next.rangeRestrict a) = prev.rangeRestrict a :=
  volumeImageDescend prev next h (Classical.choose_spec (next.rangeRestrict a).property)

theorem volumeImageTransition_onto : Function.Surjective (volumeImageTransition prev next h) :=
  volumeThickTransitionOnto prev next _ (volumeImageTransition_comm prev next h)

theorem volumeImageTransition_jump [FiniteDimensional ℂ A] :
    (Module.finrank ℂ (LinearMap.range next) : ℝ) -
      (Module.finrank ℂ (LinearMap.range prev) : ℝ) =
      (Module.finrank ℂ (LinearMap.ker (volumeImageTransition prev next h)) : ℝ) :=
  volumeThickJump _ (volumeImageTransition_onto prev next h)

end Q473Plus.Cad
