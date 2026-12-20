import Mathlib

namespace Q473

theorem commutator_depth_double {R A G : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Group G] (ρ : G →* A) (p : R) (r : ℕ) (x y : G)
    (hx : ∃ a : A, ρ x - 1 = p ^ r • a)
    (hy : ∃ b : A, ρ y - 1 = p ^ r • b) :
    ∃ c : A, ρ (x * y * x⁻¹ * y⁻¹) - 1 = p ^ (r * 2) • c := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨(a * b - b * a) * ρ (x⁻¹ * y⁻¹), ?_⟩
  have h : ρ x * ρ y - ρ y * ρ x = p ^ (r * 2) • (a * b - b * a) := by
    calc
      _ = (ρ x - 1) * (ρ y - 1) - (ρ y - 1) * (ρ x - 1) := by noncomm_ring
      _ = _ := by
        rw [ha, hb, mul_two, pow_add, mul_smul, smul_sub, smul_sub,
          smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  rw [← smul_mul_assoc, ← h, sub_mul, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul]
  simp [mul_assoc]

end Q473
