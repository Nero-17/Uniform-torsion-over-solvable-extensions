import Mathlib

namespace Q473Plus.Lie.Grid.Model
open scoped commutatorElement

variable {p d : ℕ} [Fact p.Prime]

theorem scaled_commutator24
    (a b : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (A B : Matrix (Fin d) (Fin d) ℤ_[p]) (r s : ℕ)
    (ha : a.val - 1 = (p : ℤ_[p]) ^ r • A)
    (hb : b.val - 1 = (p : ℤ_[p]) ^ s • B) :
    (⁅a,b⁆).val - 1 = (p : ℤ_[p]) ^ (r+s) •
      ((A * B - B * A) * (a⁻¹).val * (b⁻¹).val) := by
  have diff : a.val * b.val - b.val * a.val =
      (p : ℤ_[p]) ^ (r+s) • (A * B - B * A) := by
    calc
      _ = (a.val - 1) * (b.val - 1) - (b.val - 1) * (a.val - 1) := by noncomm_ring
      _ = _ := by
        rw [ha, hb, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
          smul_smul, smul_smul, pow_add, mul_comm ((p : ℤ_[p]) ^ s) ((p : ℤ_[p]) ^ r),
          smul_sub]
  have ca : a.val * (a⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel a)
  have cb : b.val * (b⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel b)
  rw [← smul_mul_assoc, ← smul_mul_assoc, ← diff, sub_mul, sub_mul,
    mul_assoc b.val a.val, ca, mul_one, cb] <;> rfl

theorem derived_commutator_image24 {G : Type*} [Group G]
    (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (D : ℕ → Subgroup G) (h : ℕ)
    (step : (⁅D h, D h⁆ : Subgroup G) ≤ D (h+1))
    (a b : G) (ha : a ∈ D h) (hb : b ∈ D h) :
    ⁅τ a, τ b⁆ ∈ (D (h+1)).map τ := by
  refine ⟨⁅a,b⁆, step (Subgroup.commutator_mem_commutator ha hb), ?_⟩
  simp only [commutatorElement_def, map_mul, map_inv]

theorem derived_commutator_closed24 {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (D : ℕ → Subgroup G) (h : ℕ)
    (step : ∀ n, D (n+1) = (⁅D n, D n⁆ : Subgroup G).topologicalClosure)
    (a b : G) (ha : a ∈ D h) (hb : b ∈ D h) :
    ⁅a,b⁆ ∈ D (h+1) := by
  rw [step]
  exact (Subgroup.le_topologicalClosure (⁅D h, D h⁆ : Subgroup G))
    (Subgroup.commutator_mem_commutator ha hb)

end Q473Plus.Lie.Grid.Model


