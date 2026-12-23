import Mathlib

namespace Q473.Paper1912

theorem character_units {H L V : Type*} [Group H] [Field L] [AddCommGroup V]
    [Module L V] (ρ : H →* Module.End L V) (w : V) (hw : w ≠ 0)
    (ψ : H → L) (he : ∀ h, ρ h w = ψ h • w) :
    ∃! χ : H →* Lˣ, ∀ h, (χ h : L) = ψ h := by
  have e : ψ 1 = 1 := by
    apply smul_left_injective L hw
    change ψ 1 • w = (1 : L) • w
    rw [← he, map_one, one_smul] <;> rfl
  have m (a b : H) : ψ (a * b) = ψ a * ψ b := by
    apply smul_left_injective L hw
    change ψ (a * b) • w = (ψ a * ψ b) • w
    rw [← he, map_mul, Module.End.mul_apply, he b, map_smul, he a,
      mul_comm (ψ a), mul_smul]
  let u (a : H) : Lˣ :=
    ⟨ψ a, ψ a⁻¹, by rw [← m, mul_inv_cancel, e], by rw [← m, inv_mul_cancel, e]⟩
  let χ : H →* Lˣ :=
    { toFun := u
      map_one' := Units.ext e
      map_mul' := fun a b => Units.ext (m a b) }
  refine ⟨χ, fun _ => rfl, ?_⟩
  intro φ hφ
  ext a
  exact hφ a

end Q473.Paper1912
