import Image24
open MvPolynomial
namespace Cartier473
variable {σ R : Type*} [CommSemiring R]
theorem chartRename25_homogeneous (i : σ) (n : ℕ)
    (p : MvPolynomial (Option {j : σ // j ≠ i}) R) :
    (rename (chartVariableEquiv24 i) p).IsHomogeneous n ↔ p.IsHomogeneous n := by
  constructor
  · intro h
    have e := h.rename (chartVariableEquiv24 i).symm
    rw [chartRename24_left] at e
    exact e
  · intro h
    exact h.rename (chartVariableEquiv24 i)
end Cartier473
