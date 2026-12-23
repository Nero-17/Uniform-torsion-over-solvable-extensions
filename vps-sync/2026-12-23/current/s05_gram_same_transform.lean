import s05_rational_clear
import s05_gram_expand
import s05_skew_hyperbolic

namespace Q473.SameTransform1361
open RationalClear
open SkewHyperbolic (Z)

section
variable {R B : Type*} [Ring R] [Ring B] [Algebra ℚ B]

theorem mapA (f : R →+* B) (a c : ℤ) :
    f.mapMatrix (A (a : R) (c : R)) = GramExpand1361.A B a c := by
  rw [entries]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, GramExpand1361.A,
      Algebra.smul_def]

theorem mapH (f : R →+* B) (x : R) :
    f.mapMatrix (H x) = GramExpand1361.H (f x) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, H, GramExpand1361.H]

theorem sameD (p : ℤ) :
    D (algebraMap ℚ B (p : ℚ)⁻¹) (p : B) = GramExpand1361.D B p := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [D, GramExpand1361.D, Algebra.smul_def]
end

variable {E S : Type*} [Ring E] [StarRing E] [Ring S] [StarRing S]
    [Algebra ℚ S] (ι : E →+* S) (hs : ∀ x, ι (star x) = star (ι x))
include hs

theorem mapZ (z : E) : ι.mapMatrix (Z z) = Z (ι z) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Z, RingHom.mapMatrix_apply, Matrix.map_apply, hs]

theorem sameT (a c p : ℤ) (z : E) :
    let f : M E →+* M S := ι.mapMatrix
    let F : M (M E) →+* M (M S) := f.mapMatrix
    F (A (a : M E) (c : M E)) * F (H (Z z)) *
      D (algebraMap ℚ (M S) (p : ℚ)⁻¹) (p : M S) =
      GramExpand1361.T a c p (Z (ι z)) := by
  dsimp only
  unfold GramExpand1361.T
  rw [mapA, mapH, mapZ ι hs, sameD]

set_option maxHeartbeats 1000000 in
theorem sameTransform (a c p : ℤ) (hp : p ≠ 0) (z : E) :
    let f : M E →+* M S := ι.mapMatrix
    let F : M (M E) →+* M (M S) := f.mapMatrix
    let T := GramExpand1361.T a c p (Z (ι z))
    ∃ U : M (M S), T * U = 1 ∧ U * T = 1 ∧
      p • T = F (A (a : M E) (c : M E) * H (Z z) * D 1 ((p : M E)^2)) ∧
      p • U = F (D ((p : M E)^2) 1 * (H (-Z z) * Ai (a : M E) (c : M E))) := by
  intro f F T
  have e := sameT ι hs a c p z
  dsimp only at e
  unfold T
  rw [← e]
  exact ⟨_, RationalClear.clear f a c p hp (Z z)⟩

end Q473.SameTransform1361
