import Mathlib

/-! An open kernel gives local constancy. A bound on the size of the
image gives a set-theoretic encoding by matrices over the field of three elements. -/

namespace Q473.ModelBridge

/-- Every point has a neighborhood on which the action is constant. -/
theorem continuous_of_open_ker {G D : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group D] [TopologicalSpace D] [DiscreteTopology D]
    (ρ : G →* D) (hker : IsOpen (ρ.ker : Set G)) : Continuous ρ := by
  apply continuous_def.mpr
  intro s _
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ht : Continuous (fun y : G => x⁻¹ * y) := continuous_const.mul continuous_id
  refine Filter.mem_of_superset ((hker.preimage ht).mem_nhds ?_) ?_
  · change ρ (x⁻¹ * x) = 1
    rw [inv_mul_cancel, map_one]
  · intro y hy
    change ρ (x⁻¹ * y) = 1 at hy
    have he : ρ y = ρ x := by
      calc
        ρ y = ρ (x * (x⁻¹ * y)) := by rw [mul_inv_cancel_left]
        _ = ρ x := by rw [map_mul, hy, mul_one]
    change ρ y ∈ s
    rw [he]
    exact hx

/-- This encoding asks only for injectivity on the underlying finite set. -/
theorem exists_injective_mod_three {X : Type*} [Finite X] (g : ℕ)
    (hX : Nat.card X ≤ 3 ^ ((2 * g) ^ 4)) :
    ∃ red : X → Fin ((2 * g) ^ 2) → Fin ((2 * g) ^ 2) → ZMod 3,
      Function.Injective red := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  have hcard : Fintype.card X ≤
      Fintype.card (Fin ((2 * g) ^ 2) → Fin ((2 * g) ^ 2) → ZMod 3) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul,
      show (2 * g) ^ 2 * (2 * g) ^ 2 = (2 * g) ^ 4 by ring]
    exact hX
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨e, e.injective⟩

end Q473.ModelBridge
