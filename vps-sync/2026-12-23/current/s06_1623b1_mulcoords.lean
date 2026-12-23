import Mathlib

namespace Q473.S06.MulCoords

open Module

variable {n m : ℕ} (ρ : Fin m → Matrix (Fin n) (Fin n) ℤ)

/-- Integral endomorphisms commuting with each of the action matrices. -/
def commuting : Subalgebra ℤ (Matrix (Fin n) (Fin n) ℤ) :=
  Subalgebra.centralizer ℤ (Set.range ρ)

theorem mem_commuting (x : Matrix (Fin n) (Fin n) ℤ) :
    x ∈ commuting ρ ↔ ∀ t, ρ t * x - x * ρ t = 0 := by
  rw [commuting, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h t
    exact sub_eq_zero.mpr (h _ ⟨t, rfl⟩)
  · rintro h _ ⟨t, rfl⟩
    exact sub_eq_zero.mp (h t)

/-- The submodule basis theorem over a PID includes the zero submodule. -/
noncomputable def integralBasis : Σ d : ℕ, Basis (Fin d) ℤ (commuting ρ) :=
  Submodule.basisOfPid (Module.Free.chooseBasis ℤ (Matrix (Fin n) (Fin n) ℤ))
    (commuting ρ).toSubmodule

noncomputable def constants (i j k : Fin (integralBasis ρ).1) : ℤ :=
  let b := (integralBasis ρ).2
  b.coord k (b i * b j)

theorem mul_coords (x y : commuting ρ) (k : Fin (integralBasis ρ).1) :
    (integralBasis ρ).2.coord k (x * y) =
      ∑ i, ∑ j, (integralBasis ρ).2.repr x i * (integralBasis ρ).2.repr y j *
        constants ρ i j k := by
  let b := (integralBasis ρ).2
  calc
    _ = b.coord k ((∑ i, b.repr x i • b i) * (∑ j, b.repr y j • b j)) := by
      rw [b.sum_repr, b.sum_repr]
    _ = _ := by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, mul_assoc]
      <;> rfl

end Q473.S06.MulCoords
