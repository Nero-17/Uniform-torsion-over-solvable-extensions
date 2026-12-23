import Mathlib

namespace Q473.NormalTransport350
variable {K G W : Type*} [Field K] [Group G] [AddCommGroup W] [Module K W]
variable (ρ : G →* (W ≃ₗ[K] W)) (N : Subgroup G) [N.Normal]

abbrev Stable := {U : Submodule K W // ∀ n ∈ N, ∀ x ∈ U, ρ n x ∈ U}

def move (g : G) (U : Stable ρ N) : Stable ρ N := by
  refine ⟨U.val.map (ρ g).toLinearMap, ?_⟩
  rintro n hn _ ⟨x,hx,rfl⟩
  have h := (inferInstance : N.Normal).conj_mem n hn g⁻¹
  refine ⟨_, U.property _ h x hx, ?_⟩
  change ρ g (ρ (g⁻¹ * n * (g⁻¹)⁻¹) x) = ρ n (ρ g x)
  rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul, ← map_mul]
  simp [← mul_assoc]

theorem move_mul (g h : G) (U : Stable ρ N) :
    move ρ N (g*h) U = move ρ N g (move ρ N h U) := by
  apply Subtype.ext
  change U.val.map (ρ (g*h)).toLinearMap =
    (U.val.map (ρ h).toLinearMap).map (ρ g).toLinearMap
  rw [map_mul]
  exact Submodule.map_comp (ρ h).toLinearMap (ρ g).toLinearMap U.val

theorem move_one (U : Stable ρ N) : move ρ N 1 U = U := by
  apply Subtype.ext
  change U.val.map (ρ 1).toLinearMap = U.val
  rw [map_one]
  exact Submodule.map_id _

def transport (g : G) : Stable ρ N ≃o Stable ρ N where
  toFun := move ρ N g
  invFun := move ρ N g⁻¹
  left_inv U := by rw [← move_mul, inv_mul_cancel, move_one]
  right_inv U := by rw [← move_mul, mul_inv_cancel, move_one]
  map_rel_iff' := by
    intro U V
    change move ρ N g U ≤ move ρ N g V ↔ U ≤ V
    constructor
    · intro h
      have t : move ρ N g⁻¹ (move ρ N g U) ≤ move ρ N g⁻¹ (move ρ N g V) :=
        Submodule.map_mono (show (move ρ N g U).val ≤ (move ρ N g V).val from h)
      rwa [← move_mul, ← move_mul, inv_mul_cancel, move_one, move_one] at t
    · intro h
      exact Submodule.map_mono (show U.val ≤ V.val from h)

theorem transport_mul (g h : G) (U : Stable ρ N) :
    transport ρ N (g*h) U = transport ρ N g (transport ρ N h U) :=
  move_mul ρ N g h U

theorem fixed_iff (U : Stable ρ N) :
    (∀ g, transport ρ N g U = U) ↔ ∀ g, ∀ x ∈ U.val, ρ g x ∈ U.val := by
  constructor
  · intro h g x hx
    have t : ρ g x ∈ (transport ρ N g U).val := ⟨x,hx,rfl⟩
    rwa [h] at t
  · intro h g
    apply Subtype.ext
    change U.val.map (ρ g).toLinearMap = U.val
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact h g x hx
    · intro x hx
      refine ⟨_, h g⁻¹ x hx, ?_⟩
      change ρ g (ρ g⁻¹ x) = x
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl

end Q473.NormalTransport350
