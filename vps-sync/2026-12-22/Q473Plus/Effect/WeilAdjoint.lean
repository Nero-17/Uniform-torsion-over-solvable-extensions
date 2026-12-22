import Q473Plus.Effect.DivisionPair
namespace Q473Plus.Effect.RankTables
variable {E G W : Type} [Ring E] [StarRing E] [AddCommGroup G]

theorem adjoint_mod_level (ρ : E →+* AddMonoid.End G) (σ : G ≃+ G) (γ : E ≃+* E)
    (compat : ∀ f x, ρ (γ f) x = σ (ρ f (σ.symm x)))
    (pair : G → G → W) (nd : ∀ y z, (∀ x, pair x y = pair x z) → y = z)
    (twist : W → W) (galois : ∀ x y, pair (σ x) (σ y) = twist (pair x y))
    (adj : ∀ f x y, pair (ρ f x) y = pair x (ρ (star f) y)) (f : E) :
    ρ (γ (star f) - star (γ f)) = 0 := by
  rw [map_sub,sub_eq_zero]
  apply AddMonoidHom.ext
  intro y
  change ρ (γ (star f)) y = ρ (star (γ f)) y
  apply nd
  intro x
  obtain ⟨v,rfl⟩ := σ.surjective x
  obtain ⟨w,rfl⟩ := σ.surjective y
  rw [← adj (γ f),compat,compat,σ.symm_apply_apply,σ.symm_apply_apply,galois,galois,adj]

theorem positive_trace_separates (tr : E →+ ℤ)
    (pos : ∀ y : E, y ≠ 0 → 0 < tr (star y * y)) (y : E)
    (div : ∀ u : ℕ, 0 < u → ∃ z : E, y = (3:ℕ)^u • z) : y = 0 := by
  by_contra hy
  have hp := pos y hy
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (tr (star y * y)).toNat (show 1 < (3:ℕ) by decide)
  obtain ⟨z,hz⟩ := div (u+1) (by omega)
  have ht : tr (star y * y) = (3:ℤ)^(u+1) * tr (star y * z) := by
    calc
      _ = tr (star y * ((3:ℕ)^(u+1) • z)) := congrArg (fun w => tr (star y * w)) hz
      _ = _ := by rw [mul_smul_comm,map_nsmul,nsmul_eq_mul];norm_cast
  have hp' : 0 < tr (star y * z) := pos_of_mul_pos_right (ht ▸ hp) (by positivity)
  have hle := mul_le_mul_of_nonneg_left (show 1 ≤ tr (star y * z) by omega)
    (show 0 ≤ (3:ℤ)^(u+1) by positivity)
  have hu' : tr (star y * y) < (3:ℤ)^u := by
    have htNat : ((tr (star y * y)).toNat : ℤ) < (3:ℤ)^u := by exact_mod_cast hu
    omega
  rw [pow_succ] at ht hle
  omega
end Q473Plus.Effect.RankTables
