import G82Equiv

namespace Audit.G82

theorem coprime_smul_injective_three_power (p u : ℕ) (hc : Nat.Coprime p 3)
    (N : Type*) [AddCommGroup N] [Module (ZMod (3 ^ u)) N] :
    Function.Injective (fun y : N => (p : ZMod (3 ^ u)) • y) := by
  have hu : IsUnit (p : ZMod (3 ^ u)) :=
    (ZMod.isUnit_iff_coprime p (3 ^ u)).2 (hc.pow_right u)
  obtain ⟨v, hv⟩ := hu
  intro x y he
  change (p : ZMod (3 ^ u)) • x = (p : ZMod (3 ^ u)) • y at he
  rw [← hv] at he
  simpa only [← mul_smul, Units.inv_mul, one_smul] using
    congrArg (fun z : N => (↑(v⁻¹) : ZMod (3 ^ u)) • z) he

theorem equivariant_of_coprime_three_power (p u : ℕ) (hc : Nat.Coprime p 3)
    {M N G : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod (3 ^ u)) M] [Module (ZMod (3 ^ u)) N]
    (source : G → M →ₗ[ZMod (3 ^ u)] M) (target : G → N →ₗ[ZMod (3 ^ u)] N)
    (T : M ≃ₗ[ZMod (3 ^ u)] N)
    (h : ∀ g x, (p : ZMod (3 ^ u)) • T (source g x) =
      target g ((p : ZMod (3 ^ u)) • T x)) :
    (∀ g x, T (source g x) = target g (T x)) ∧
    (∀ g y, T.symm (target g y) = source g (T.symm y)) :=
  equivariant_of_scaled (p : ZMod (3 ^ u))
    (coprime_smul_injective_three_power p u hc N) source target T h

end Audit.G82
