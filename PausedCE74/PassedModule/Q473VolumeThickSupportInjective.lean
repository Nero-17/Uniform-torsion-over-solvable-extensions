import Mathlib
open Module
namespace Q473Plus.Cad

theorem volume_thick_support_injective {M H : Type}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup H] [Module ℂ H]
    (principal : M →ₗ[ℂ] H) (T : Module.End ℂ M)
    (kill : ∀ x, principal x = 0 → T x = 0)
    (stable : ∀ x, T (T x) = 0 → T x = 0) :
    Function.Injective ((LinearMap.range T).mkQ.comp (LinearMap.ker principal).subtype) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro y hy
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hy
  obtain ⟨x, hx⟩ := hy
  change T x = y.val at hx
  have h : T (T x) = 0 := by
    rw [hx]
    exact kill y.val (LinearMap.mem_ker.mp y.property)
  change y = 0
  exact Subtype.ext (hx.symm.trans (stable x h))

theorem volume_thick_support_rank {M H : Type}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup H] [Module ℂ H]
    (principal : M →ₗ[ℂ] H) (T : Module.End ℂ M)
    (kill : ∀ x, principal x = 0 → T x = 0)
    (stable : ∀ x, T (T x) = 0 → T x = 0) :
    finrank ℂ (LinearMap.ker principal) ≤ finrank ℂ (M ⧸ LinearMap.range T) :=
  LinearMap.finrank_le_finrank_of_injective (volume_thick_support_injective principal T kill stable)

end Q473Plus.Cad
