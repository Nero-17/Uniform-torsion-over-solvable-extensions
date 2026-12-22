import Q473Plus.Effect.HilbertArithmetic
namespace Q473Plus.Effect.Payload
open Matrix
def additionGraphRows : Matrix (Fin 3) (Fin 2) ℤ := !![1,0;0,1;1,1]
theorem additionGraph_pullback (s : ℤ) :
    additionGraphRows.transpose * (s • additionGraphRows) = graphPolarMatrix s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, additionGraphRows, graphPolarMatrix] <;> ring

theorem graph_rr_square {a : ℕ} (s : ℤ)
    (J : Matrix (Fin (2*a)) (Fin (2*a)) ℤ) (principal : IsUnit J.det)
    {χ : ℤ} (rr : χ^2 = (kroneckerMap (fun x y : ℤ => x*y)
      (additionGraphRows.transpose * (s • additionGraphRows)) J).det) :
    χ^2 = (graphPolarMatrix s).det ^ (2*a) := by
  rw [additionGraph_pullback, Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin] at rr
  rcases Int.isUnit_iff.mp principal with h | h <;> simpa [h] using rr

theorem source_rr_square {a : ℕ} (s : ℤ)
    (J : Matrix (Fin (2*a)) (Fin (2*a)) ℤ) (principal : J.det = 1)
    {χ : ℤ} (rr : χ^2 = (s • J).det) : χ^2 = s^(2*a) := by
  rw [Matrix.det_smul, principal, mul_one, Fintype.card_fin] at rr
  exact rr
end Q473Plus.Effect.Payload
