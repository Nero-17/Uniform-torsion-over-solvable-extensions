import Audit04Join
import MetricSharpFixed

namespace Q473Plus.Effect.RankTables
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix

variable {R V : Type} [Ring R] [Algebra ℚ R] [StarRing R]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V]
    [SMulCommClass R ℚ V] [FiniteDimensional ℚ R]

noncomputable def audit04PolarMatrix {P : ℕ} (s : PolarPrime P) (z : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    let column : Fin 4 → R := Pi.single j (1 : R)
    let image := polarT s.prime.ne_zero s.a s.c (skew z)
      ((column 0, column 1), (column 2, column 3))
    ![image.1.1, image.1.2, image.2.1, image.2.2] i

/-- Supply the factorisation witness consumed by sharp_four_product_disc
    from the matrix of the homology action in two equal blocks. -/
theorem audit04_polar_factor {ι : Type} [Fintype ι] [DecidableEq ι]
    (basis : Basis (ι ⊕ ι) ℚ (Fin 4 → V))
    {P : ℕ} (s : PolarPrime P) (z : R)
    (a c p : ℚ) (hp : p ≠ 0) (Z : Matrix ι ι ℚ)
    (coordinates : LinearMap.toMatrix basis basis (fourRep R V (audit04PolarMatrix s z)) =
      fromBlocks (1 : Matrix ι ι ℚ) (c • (1 : Matrix ι ι ℚ))
        (a • (1 : Matrix ι ι ℚ)) ((1 + a*c) • (1 : Matrix ι ι ℚ)) *
      fromBlocks 1 0 Z 1 *
      fromBlocks (p⁻¹ • (1 : Matrix ι ι ℚ)) 0 0 (p • (1 : Matrix ι ι ℚ))) :
    ∃ N : Matrix (Fin 4) (Fin 4) R, (fourRep R V N).det = 1 ∧ (audit04PolarMatrix s z)ᴴ * audit04PolarMatrix s z = Nᴴ * N := by
  refine ⟨audit04PolarMatrix s z, ?_, rfl⟩
  rw [← LinearMap.det_toMatrix basis, coordinates]
  exact Q473Plus.Audit04.homology_transform_det a c p hp Z

end Q473Plus.Effect.RankTables

