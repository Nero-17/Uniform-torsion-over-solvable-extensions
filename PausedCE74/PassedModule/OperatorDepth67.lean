import ExpLattice66
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace Q473Plus.Lie
open Matrix
variable {p d n : ℕ} [Fact p.Prime]
theorem matrix_depth67 {U V : Matrix (Fin d) (Fin d) ℤ_[p]}
    (h : ∃ Z : Matrix (Fin d) (Fin d) ℤ_[p], U - V = (p : ℤ_[p])^n • Z)
    (w : Fin d → ℤ_[p]) :
    ∃ z : Fin d → ℤ_[p], U *ᵥ w - V *ᵥ w = (p : ℤ_[p])^n • z := by
  obtain ⟨Z,hZ⟩ := h
  refine ⟨Z *ᵥ w, ?_⟩
  rw [← Matrix.sub_mulVec, hZ, Matrix.smul_mulVec]
theorem matrix_fixed_transfer67 {U V : Matrix (Fin d) (Fin d) ℤ_[p]}
    (h : ∃ Z : Matrix (Fin d) (Fin d) ℤ_[p], U - V = (p : ℤ_[p])^n • Z)
    (w : Fin d → ℤ_[p]) (a : ℤ_[p]) :
    (∃ z : Fin d → ℤ_[p], U *ᵥ w - a • w = (p : ℤ_[p])^n • z) ↔
    (∃ z : Fin d → ℤ_[p], V *ᵥ w - a • w = (p : ℤ_[p])^n • z) := by
  obtain ⟨t, ht⟩ := matrix_depth67 h w
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z - t, ?_⟩
    rw [smul_sub, ← hz, ← ht]
    abel
  · rintro ⟨z,hz⟩
    refine ⟨t + z, ?_⟩
    rw [smul_add, ← ht, ← hz]
    abel
end Q473Plus.Lie
