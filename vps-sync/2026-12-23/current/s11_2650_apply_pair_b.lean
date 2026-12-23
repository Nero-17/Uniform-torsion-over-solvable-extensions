import Mathlib

namespace Q473.CE74.Apply2650B

variable {G : Type*} [Group G]

/-- The ambient group is the open stabilizer. C denotes H U_j.
Representatives in B enumerate the entire slice. -/
theorem kernel_iff (B C : Subgroup G) (x : G) :
    (∀ b ∈ B, (↑(x * b) : G ⧸ C) = (↑b : G ⧸ C)) ↔
      ∀ b ∈ B, b⁻¹ * x * b ∈ C := by
  constructor
  · intro h b hb
    have t : b⁻¹ * (x * b) ∈ C := QuotientGroup.eq.mp (h b hb).symm
    rwa [← mul_assoc] at t
  · intro h b hb
    symm
    apply QuotientGroup.eq.mpr
    rw [← mul_assoc]
    exact h b hb

theorem trivial_on_slices (N B H : Subgroup G) [N.Normal]
    (C : ℕ → Subgroup G) (incl : ∀ j, H ≤ C j)
    (small : N ⊓ B ≤ H) (x : G) (hx : x ∈ N ⊓ B) :
    ∀ j, ∀ b ∈ B, (↑(x * b) : G ⧸ C j) = (↑b : G ⧸ C j) := by
  intro j
  apply (kernel_iff B (C j) x).mpr
  intro b hb
  apply incl j
  apply small
  refine ⟨?_, B.mul_mem (B.mul_mem (B.inv_mem hb) hx.2) hb⟩
  have hconj := (inferInstance : N.Normal).conj_mem x hx.1 b⁻¹
  rw [inv_inv] at hconj
  exact hconj

end Q473.CE74.Apply2650B
