import Mathlib

namespace Q473.CE74.IntegralFactor2751

variable {F G B L : Type*} [Group F] [Group G] [Group B]
  [AddCommGroup L] [Module ℤ L] [Module.Free ℤ L] [Module.Finite ℤ L]

/-- Descend on the same lattice by choosing lifts in the total group.
The choice disappears because the fibre is exactly the kernel. -/
theorem descend (i : F →* G) (p : G →* B) (onto : Function.Surjective p)
    (hex : i.range = p.ker) (ρ : G →* (L ≃ₗ[ℤ] L)) (triv : ρ.comp i = 1) :
    ∃ σ : B →* (L ≃ₗ[ℤ] L), σ.comp p = ρ ∧ σ.range = ρ.range ∧
      ∀ τ : B →* (L ≃ₗ[ℤ] L), τ.comp p = ρ → τ = σ := by
  choose s hs using onto
  have same (x y : G) (h : p x = p y) : ρ x = ρ y := by
    have hmem : x⁻¹ * y ∈ i.range := by
      rw [hex]
      change p (x⁻¹ * y) = 1
      rw [map_mul, map_inv, h, inv_mul_cancel]
    obtain ⟨f, hf⟩ := hmem
    have ht : ρ (i f) = 1 := DFunLike.congr_fun triv f
    rw [hf, map_mul, map_inv] at ht
    exact inv_mul_eq_one.mp ht
  let σ : B →* (L ≃ₗ[ℤ] L) :=
    { toFun := fun b => ρ (s b)
      map_one' := (same (s 1) 1 (by rw [hs, map_one])).trans (map_one ρ)
      map_mul' := fun b c =>
        (same (s (b*c)) (s b * s c) (by rw [hs, map_mul, hs, hs])).trans
          (map_mul ρ (s b) (s c)) }
  have pull (x : G) : σ (p x) = ρ x := same (s (p x)) x (hs (p x))
  refine ⟨σ, DFunLike.ext _ _ pull, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      exact ⟨s b, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨p x, pull x⟩
  · intro τ hτ
    apply DFunLike.ext
    intro b
    calc
      τ b = τ (p (s b)) := congrArg τ (hs b).symm
      _ = ρ (s b) := DFunLike.congr_fun hτ (s b)
      _ = σ b := rfl

end Q473.CE74.IntegralFactor2751
#print axioms Q473.CE74.IntegralFactor2751.descend
