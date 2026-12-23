import Mathlib

namespace Q473.L1264

theorem fixes_coordinate_field_iff
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {T ι : Type*} [MulAction (Ω ≃ₐ[F] Ω) T]
    (c : T → ι → Ω) (hc : Function.Injective c)
    (he : ∀ (σ : Ω ≃ₐ[F] Ω) t i, c (σ • t) i = σ (c t i))
    (σ : Ω ≃ₐ[F] Ω) :
    (∀ x ∈ IntermediateField.adjoin F
      (Set.range fun p : T × ι => c p.1 p.2), σ x = x) ↔
    ∀ t : T, σ • t = t := by
  constructor
  · intro h t
    apply hc
    funext i
    rw [he]
    exact h _ (IntermediateField.subset_adjoin F _ ⟨(t, i), rfl⟩)
  · intro h
    let K : IntermediateField F Ω :=
      { carrier := {x | σ x = x}
        zero_mem' := map_zero σ
        one_mem' := map_one σ
        add_mem' := by
          intro x y hx hy
          exact (map_add σ x y).trans (congrArg₂ (· + ·) hx hy)
        mul_mem' := by
          intro x y hx hy
          exact (map_mul σ x y).trans (congrArg₂ (· * ·) hx hy)
        inv_mem' := by
          intro x hx
          exact (map_inv₀ σ x).trans (congrArg Inv.inv hx)
        algebraMap_mem' := fun r => σ.commutes r }
    have le : IntermediateField.adjoin F
        (Set.range fun p : T × ι => c p.1 p.2) ≤ K := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨⟨t, i⟩, rfl⟩
      change σ (c t i) = c t i
      rw [← he, h]
    exact fun _ hx => le hx

end Q473.L1264

