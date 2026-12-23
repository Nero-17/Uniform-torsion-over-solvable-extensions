import Mathlib

namespace Q473.CE74.Symplectic516
open Matrix

variable {R : Type*} [CommRing R]

theorem dual_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g b : Matrix ι ι R) (left : b * g = 1) :
    let D := fromBlocks g 0 0 bᵀ
    let Ω := fromBlocks (0 : Matrix ι ι R) (1 : Matrix ι ι R)
      (-1 : Matrix ι ι R) (0 : Matrix ι ι R)
    Dᵀ * Ω * D = Ω := by
  simp [fromBlocks_transpose, fromBlocks_multiply, ← transpose_mul, left]

theorem symplectic {n : ℕ} (g : (Matrix (Fin n) (Fin n) R)ˣ) :
    let D := fromBlocks g.val 0 0 (g⁻¹).valᵀ
    let Ω := fromBlocks (0 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin n) (Fin n) R)
      (-1 : Matrix (Fin n) (Fin n) R) (0 : Matrix (Fin n) (Fin n) R)
    Dᵀ * Ω * D = Ω := by
  exact dual_blocks g.val (g⁻¹).val (Units.inv_mul g)

end Q473.CE74.Symplectic516
