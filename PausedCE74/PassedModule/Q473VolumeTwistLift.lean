import Mathlib
namespace Q473Plus.Cad

def volumeTwistLift (L U : Type) [AddCommGroup L] [Module ℂ L]
    [AddCommGroup U] [Module ℂ U] {M H T : Type}
    [AddCommMonoid M] [Module ℂ M] [AddCommMonoid H] [Module ℂ H]
    [AddCommMonoid T] [Module ℂ T] (principal : M →ₗ[ℂ] H)
    (support : LinearMap.ker principal →ₗ[ℂ] T) : Prop :=
  ∃ (before : L →ₗ[ℂ] M) (after : M →ₗ[ℂ] U),
    (∀ x, support x = 0 → ∃ y, before y = x.val) ∧
    (∀ x, principal x = 0 → after x = 0) ∧
    LinearMap.ker (after.comp before) = LinearMap.ker before

theorem volume_twist_lift_injective {L U : Type} [AddCommGroup L] [Module ℂ L]
    [AddCommGroup U] [Module ℂ U] {M H T : Type}
    [AddCommMonoid M] [Module ℂ M] [AddCommMonoid H] [Module ℂ H]
    [AddCommMonoid T] [Module ℂ T] {principal : M →ₗ[ℂ] H}
    {support : LinearMap.ker principal →ₗ[ℂ] T}
    (h : volumeTwistLift L U principal support) : Function.Injective support := by
  obtain ⟨before, after, lift, kill, stable⟩ := h
  have zero : ∀ x, support x = 0 → x = 0 := by
    intro x hx
    obtain ⟨y, hy⟩ := lift x hx
    have hzero : y ∈ LinearMap.ker (after.comp before) := by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hy]
      exact kill x.val (LinearMap.mem_ker.mp x.property)
    rw [stable] at hzero
    exact Subtype.ext (hy.symm.trans (LinearMap.mem_ker.mp hzero))
  have cancel {X : Type} [AddCommMonoid X] [Module ℂ X] (x : X) :
      (-1 : ℂ) • x + x = 0 := by
    calc
      _ = (-1 : ℂ) • x + (1 : ℂ) • x := by rw [one_smul]
      _ = 0 := by rw [← add_smul, neg_add_cancel, zero_smul]
  intro x y hxy
  have he : x + (-1 : ℂ) • y = 0 := by
    apply zero
    rw [map_add, map_smul, hxy, add_comm]
    exact cancel _
  calc
    x = x + ((-1 : ℂ) • y + y) := by rw [cancel, add_zero]
    _ = y := by rw [← add_assoc, he, zero_add]

#print axioms volume_twist_lift_injective
end Q473Plus.Cad
