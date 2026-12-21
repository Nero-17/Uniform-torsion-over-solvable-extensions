import Mathlib
open Module Filter
namespace Q473Plus.Cad
theorem volume_two_fibre_degree
    {K k : Type} [Field K] [Field k]
    {U D I : ℕ → Type} [∀ n, Field (U n)] [∀ n, Algebra K (U n)]
    [∀ n, Fintype (D n)] [∀ n, Fintype (I n)]
    (genericBasis : ∀ n, Module.Basis (I n) K (U n))
    (closedBasis : ∀ n, Module.Basis (I n) k (D n → k))
    (n : ℕ) :
    Module.finrank K (U n) = Fintype.card (D n) := by
  calc
    _ = Fintype.card (I n) := Module.finrank_eq_card_basis (genericBasis n)
    _ = Module.finrank k (D n → k) := (Module.finrank_eq_card_basis (closedBasis n)).symm
    _ = Fintype.card (D n) := by simp [Module.finrank_pi_fintype]
end Q473Plus.Cad
