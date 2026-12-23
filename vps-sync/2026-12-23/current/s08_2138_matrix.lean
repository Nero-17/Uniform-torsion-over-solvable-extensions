import Mathlib

namespace Q473.CE74.Matrix2138
open LieAlgebra.SpecialLinear

variable (R : Type*) [CommRing R]

def E : sl (Fin 2) R := single 0 1 (by decide) (1 : R)
def F : sl (Fin 2) R := single 1 0 (by decide) (1 : R)
def H : sl (Fin 2) R := singleSubSingle 0 1 (1 : R)

theorem relations :
    ⁅H R, E R⁆ = E R + E R ∧ ⁅F R, H R⁆ = F R + F R ∧ ⁅E R, F R⁆ = H R := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Subtype.ext
    rw [sl_bracket]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] <;> ring

theorem images {M : Type*} [LieRing M] [LieAlgebra R M]
    (u : sl (Fin 2) R →ₗ⁅R⁆ M) :
    ⁅u (H R), u (E R)⁆ = (2 : R) • u (E R) ∧
    ⁅u (F R), u (H R)⁆ = (2 : R) • u (F R) ∧
    ⁅u (E R), u (F R)⁆ = u (H R) := by
  obtain ⟨he, hf, h⟩ := relations R
  simp only [← u.map_lie, he, hf, h, map_add, two_smul, and_self]

end Q473.CE74.Matrix2138
