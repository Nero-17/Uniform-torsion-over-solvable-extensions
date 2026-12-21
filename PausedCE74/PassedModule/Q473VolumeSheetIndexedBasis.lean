import Q473VolumeSameField

namespace Q473Plus.Cad

theorem volume_sheet_indexed_basis {K : Type} [Field K]
    {Y V U : ℕ → Type} [∀ n, Field (Y n)] [∀ n, Field (V n)] [∀ n, Field (U n)]
    [∀ n, Algebra K (Y n)] [∀ n, Algebra K (V n)] [∀ n, Algebra K (U n)]
    [∀ n, FiniteDimensional K (U n)]
    (resolution : ∀ n, Y n ≃ₐ[K] V n)
    (normalization : ∀ n, V n ≃ₐ[K] U n)
    {D : ℕ → Type} [∀ n, Fintype (D n)]
    (degree : ∀ n, Module.finrank K (U n) = Fintype.card (D n)) :
    (∀ n, Module.finrank K (Y n) = Fintype.card (D n)) ∧
    ∃ basis : ∀ n, Module.Basis (D n) K (U n),
      ∃ b : ∀ n, D n → Y n, (∀ n, LinearIndependent K (b n)) ∧
        ∀ n i, normalization n (resolution n (b n i)) = basis n i := by
  classical
  constructor
  · intro n
    exact ((resolution n).trans (normalization n)).toLinearEquiv.finrank_eq.trans (degree n)
  · have size (n : ℕ) : Fintype.card (Fin (Module.finrank K (U n))) = Fintype.card (D n) := by
      rw [Fintype.card_fin, degree]
    let basis : ∀ n, Module.Basis (D n) K (U n) := fun n =>
      (Module.finBasis K (U n)).reindex (Fintype.equivOfCardEq (size n))
    exact ⟨basis, volume_same_level_basis resolution normalization basis⟩

#print axioms volume_sheet_indexed_basis
end Q473Plus.Cad
