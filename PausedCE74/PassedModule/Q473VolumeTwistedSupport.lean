import Mathlib
namespace Q473Plus.Cad

def volumeTwistCondition (L U : Type) [AddCommGroup L] [Module ℂ L]
    [AddCommGroup U] [Module ℂ U] {M H T : Type}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup T] [Module ℂ T] (principal : M →ₗ[ℂ] H)
    (support : LinearMap.ker principal →ₗ[ℂ] T) : Prop :=
  ∃ (before : L →ₗ[ℂ] M) (after : M →ₗ[ℂ] U),
    (∀ x, support x = 0 → ∃ y, before y = x.val) ∧
    (∀ x, principal x = 0 → after x = 0) ∧
    LinearMap.ker (after.comp before) = LinearMap.ker before

theorem volume_twist_injective {L U : Type} [AddCommGroup L] [Module ℂ L]
    [AddCommGroup U] [Module ℂ U] {M H T : Type}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup T] [Module ℂ T] {principal : M →ₗ[ℂ] H}
    {support : LinearMap.ker principal →ₗ[ℂ] T}
    (h : volumeTwistCondition L U principal support) : Function.Injective support := by
  obtain ⟨before, after, lift, kill, stable⟩ := h
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨y, hy⟩ := lift x (LinearMap.mem_ker.mp hx)
  have hzero : y ∈ LinearMap.ker (after.comp before) := by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hy]
    exact kill x.val (LinearMap.mem_ker.mp x.property)
  rw [stable] at hzero
  change x = 0
  exact Subtype.ext (hy.symm.trans (LinearMap.mem_ker.mp hzero))

end Q473Plus.Cad
