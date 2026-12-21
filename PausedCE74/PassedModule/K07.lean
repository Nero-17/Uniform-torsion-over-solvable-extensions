import Mathlib

namespace Q473.Audit.K07

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def period (Λ : AddSubgroup V) (ℓ j : ℕ) (x : Λ) : V ⧸ Λ :=
  QuotientAddGroup.mk' Λ ((((ℓ : ℚ) ^ j)⁻¹) • (x : V))

theorem multiply (Λ : AddSubgroup V) (ℓ j : ℕ) (hp : ℓ ≠ 0) (x : Λ) :
    ℓ • period Λ ℓ (j + 1) x = period Λ ℓ j x := by
  have hn : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hp
  unfold period
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

theorem representative (Λ : AddSubgroup V) (ℓ j : ℕ) (hp : ℓ ≠ 0)
    (x y : Λ) :
    period Λ ℓ j (x + (ℓ ^ j) • y) = period Λ ℓ j x := by
  have hn : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hp
  change QuotientAddGroup.mk' Λ
    ((((ℓ : ℚ) ^ j)⁻¹) • ((x : V) + (ℓ ^ j) • (y : V))) = _
  rw [smul_add, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow,
    inv_smul_smul₀ (pow_ne_zero j hn), map_add]
  have hy : QuotientAddGroup.mk' Λ (y : V) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr y.property
  rw [hy, add_zero] <;> rfl

def induced (Λ : AddSubgroup V) (f : V →ₗ[ℚ] V)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) : (V ⧸ Λ) →+ (V ⧸ Λ) :=
  QuotientAddGroup.map Λ Λ f.toAddMonoidHom (fun x hx => hf x hx)

theorem naturality (Λ : AddSubgroup V) (ℓ j : ℕ)
    (f : V →ₗ[ℚ] V) (hf : ∀ x ∈ Λ, f x ∈ Λ) (x : Λ) :
    induced Λ f hf (period Λ ℓ j x) =
      period Λ ℓ j ⟨f x, hf x x.property⟩ := by
  change QuotientAddGroup.mk' Λ (f ((((ℓ : ℚ) ^ j)⁻¹) • (x : V))) =
    QuotientAddGroup.mk' Λ ((((ℓ : ℚ) ^ j)⁻¹) • f (x : V))
  rw [map_smul]

end Q473.Audit.K07
