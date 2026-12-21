import Mathlib
open MvPolynomial
namespace Cartier473
variable {σ R : Type*} [CommSemiring R]
noncomputable def chartVariableEquiv24 (i : σ) : Option {j : σ // j ≠ i} ≃ σ := by
  classical
  refine
    { toFun := fun x => x.elim i Subtype.val
      invFun := fun j => if h : j = i then none else some ⟨j, h⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro (_ | ⟨j, hj⟩)
    · simp
    · simp [hj]
  · intro j
    by_cases hj : j = i <;> simp [hj]

@[simp] theorem chartVariableEquiv24_none (i : σ) : chartVariableEquiv24 i none = i := rfl
@[simp] theorem chartVariableEquiv24_some (i : σ) (j : {j : σ // j ≠ i}) :
    chartVariableEquiv24 i (some j) = j.val := rfl

theorem chartRename24_left (i : σ) (p : MvPolynomial (Option {j : σ // j ≠ i}) R) :
    rename (chartVariableEquiv24 i).symm (rename (chartVariableEquiv24 i) p) = p := by
  have h : (rename (chartVariableEquiv24 i).symm).comp (rename (chartVariableEquiv24 i)) =
      AlgHom.id R (MvPolynomial (Option {j : σ // j ≠ i}) R) := by
    ext j
    simp
  exact DFunLike.congr_fun h p

theorem chartRename24_right (i : σ) (p : MvPolynomial σ R) :
    rename (chartVariableEquiv24 i) (rename (chartVariableEquiv24 i).symm p) = p := by
  have h : (rename (chartVariableEquiv24 i)).comp (rename (chartVariableEquiv24 i).symm) =
      AlgHom.id R (MvPolynomial σ R) := by
    ext j
    simp
  exact DFunLike.congr_fun h p

theorem chartRename24_some (i : σ) (p : MvPolynomial {j : σ // j ≠ i} R) :
    rename (chartVariableEquiv24 i) (rename Option.some p) =
      rename (fun j : {j : σ // j ≠ i} => j.val) p := by
  have h : (rename (chartVariableEquiv24 i)).comp (rename Option.some) =
      (rename (fun j : {j : σ // j ≠ i} => j.val) :
        MvPolynomial {j : σ // j ≠ i} R →ₐ[R] MvPolynomial σ R) := by
    ext j
    simp
  exact DFunLike.congr_fun h p
end Cartier473
