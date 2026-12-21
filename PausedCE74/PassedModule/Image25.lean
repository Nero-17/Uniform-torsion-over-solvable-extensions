import Image24
open MvPolynomial
namespace Cartier473
variable {σ R : Type*} [CommSemiring R]
theorem chartRename25_homogeneous (i : σ) (n : ℕ)
    (p : MvPolynomial (Option {j : σ // j ≠ i}) R) :
    (rename (chartVariableEquiv24 i) p).IsHomogeneous n ↔ p.IsHomogeneous n := by
  exact MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff (chartVariableEquiv24 i).injective
end Cartier473
