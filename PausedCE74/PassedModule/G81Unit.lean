import G82Equiv

namespace Audit.G82

theorem equivariant_mod_three_power (p u : ℕ) (hp : p.Prime) (hne : p ≠ 3)
    {M N G : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod (3 ^ u)) M] [Module (ZMod (3 ^ u)) N]
    (source : G → M →ₗ[ZMod (3 ^ u)] M) (target : G → N →ₗ[ZMod (3 ^ u)] N)
    (T : M ≃ₗ[ZMod (3 ^ u)] N)
    (h : ∀ g x, (p : ZMod (3 ^ u)) • T (source g x) =
      target g ((p : ZMod (3 ^ u)) • T x)) :
    (∀ g x, T (source g x) = target g (T x)) ∧
    (∀ g y, T.symm (target g y) = source g (T.symm y)) := by
  have hc : Nat.Coprime p 3 :=
    (Nat.coprime_primes hp (by decide : Nat.Prime 3)).2 hne
  have hu : IsUnit (p : ZMod (3 ^ u)) :=
    (ZMod.isUnit_iff_coprime p (3 ^ u)).2 (hc.pow_right u)
  refine equivariant_of_scaled (p : ZMod (3 ^ u)) ?_ source target T h
  obtain ⟨v, hv⟩ := hu
  intro x y he
  change (p : ZMod (3 ^ u)) • x = (p : ZMod (3 ^ u)) • y at he
  rw [← hv] at he
  simpa only [← mul_smul, Units.inv_mul, one_smul] using
    congrArg (fun z : N => (↑(v⁻¹) : ZMod (3 ^ u)) • z) he

end Audit.G82
