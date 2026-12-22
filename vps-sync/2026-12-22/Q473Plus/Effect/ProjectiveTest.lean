import Q473Plus.Effect.NormalizeTest
import Q473Plus.Effect.MoveQuery
namespace Q473Plus.Effect.Atlas
open MvPolynomial Q473Plus.Effect.RankTables
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

def projectiveTest (one : R) (a : Fin r → Fin r → I) (u v : Fin r → I) : Test R I :=
  normalizeTest one (fun i => matrixSum one fun j => .mul (.var (a i j)) (.var (u j))) v

theorem projectiveTest_spec (c : R → k) (one : R) (a : Fin r → Fin r → I)
    (u v : Fin r → I) (x : I → Ω) :
    (projectiveTest one a u v).holds c x ↔
      let w := (Matrix.of fun i j => x (a i j)).mulVec (x ∘ u)
      ∃ h : w ≠ 0, x ∘ v = normalizeProjective w h := by
  rw [projectiveTest,normalizeTest_spec]
  have eq : (fun i => aeval x ((matrixSum one fun j =>
      Formula.mul (.var (a i j)) (.var (u j))).poly c)) =
      (Matrix.of fun i j => x (a i j)).mulVec (x ∘ u) := by
    funext i
    simp [matrixSum_spec,Formula.poly,Matrix.mulVec,dotProduct]
  rw [eq]
end Q473Plus.Effect.Atlas
