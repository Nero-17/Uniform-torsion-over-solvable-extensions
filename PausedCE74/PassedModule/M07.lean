import L07

namespace Q473.Audit.K07

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem period_fibre (Λ : AddSubgroup V) (ℓ j : ℕ) (hp : ℓ ≠ 0)
    (x y : Λ) :
    period Λ ℓ j x = period Λ ℓ j y ↔
      ∃ w : Λ, x = y + (ℓ ^ j) • w := by
  constructor
  · intro h
    have hz : QuotientAddGroup.mk' Λ
        ((((ℓ : ℚ) ^ j)⁻¹) • ((x : V) - (y : V))) = 0 := by
      rw [smul_sub, map_sub]
      exact sub_eq_zero.mpr h
    have hw : (((ℓ : ℚ) ^ j)⁻¹) • ((x : V) - (y : V)) ∈ Λ :=
      (QuotientAddGroup.eq_zero_iff _).mp hz
    refine ⟨⟨_, hw⟩, ?_⟩
    apply Subtype.ext
    change (x : V) = (y : V) + (ℓ ^ j) •
      ((((ℓ : ℚ) ^ j)⁻¹) • ((x : V) - (y : V)))
    have hn : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hp
    rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow,
      smul_inv_smul₀ (pow_ne_zero j hn)]
    abel
  · rintro ⟨w, rfl⟩
    exact representative Λ ℓ j hp y w

theorem period_torsion_natural (Λ : AddSubgroup V) (ℓ j : ℕ)
    (hp : Nat.Prime ℓ) (z : V ⧸ Λ) (hz : (ℓ ^ j) • z = 0) :
    ∃ x : Λ, period Λ ℓ j x = z ∧
      ∀ (f : V →ₗ[ℚ] V) (hf : ∀ v ∈ Λ, f v ∈ Λ),
        induced Λ f hf z = period Λ ℓ j ⟨f x, hf x x.property⟩ ∧
        (ℓ ^ j) • induced Λ f hf z = 0 ∧
        ∀ i, ℓ • induced Λ f hf (period Λ ℓ (i + 1) x) =
          induced Λ f hf (period Λ ℓ i x) := by
  obtain ⟨x, hx, ht⟩ := tower_surjective_at_level Λ ℓ hp.ne_zero j z hz
  refine ⟨x, hx, ?_⟩
  intro f hf
  refine ⟨?_, ?_, ?_⟩
  · rw [← hx]
    exact naturality Λ ℓ j f hf x
  · rw [← map_nsmul, hz, map_zero]
  · intro i
    rw [← map_nsmul, ht i]

end Q473.Audit.K07
