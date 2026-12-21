import ExpLattice66
namespace Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {M N : Type*}
  [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module ℤ_[p] N]

theorem tate_sand69 {d : ℕ} (f : M →ₗ[ℤ_[p]] N) (g : N →ₗ[ℤ_[p]] M)
    (D : ℤ_[p]) (comp : ∀ y, f (g y) = D • y)
    (b : M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p])) (a k : ℕ) (hak : a ≤ k)
    (u : ℤ_[p]ˣ) (fac : D = (p : ℤ_[p])^a * ↑u) :
    (∀ y : N, (p : ℤ_[p])^k • y ∈ LinearMap.range f) ∧
    ∀ y : N, ∃ c : Fin d → ℤ_[p], f (b.symm c) = (p : ℤ_[p])^k • y ∧
      ∀ i, c i = (p : ℤ_[p])^(k-a) * (↑(u⁻¹) : ℤ_[p]) * b (g y) i := by
  have lift (y : N) : f (((p : ℤ_[p])^(k-a) * (↑(u⁻¹) : ℤ_[p])) • g y) = (p : ℤ_[p])^k • y := by
    rw [map_smul, comp, fac, ← mul_smul]
    congr 1
    rw [mul_mul_mul_comm, Units.inv_mul, mul_one, ← pow_add, Nat.sub_add_cancel hak]
  refine ⟨fun y => ⟨_, lift y⟩, ?_⟩
  intro y
  refine ⟨b (((p : ℤ_[p])^(k-a) * (↑(u⁻¹) : ℤ_[p])) • g y), ?_, ?_⟩
  · rw [b.symm_apply_apply, lift]
  · intro i
    rw [map_smul, Pi.smul_apply, smul_eq_mul]

end Q473Plus.Lie
