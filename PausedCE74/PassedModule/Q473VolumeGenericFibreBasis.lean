import Q473VolumeSheetIndexedBasis
import Mathlib.FieldTheory.PrimitiveElement
import Q473VolumeSameField

namespace Q473Plus.Cad

theorem volume_generic_fibre_basis {K : Type} [Field K]
    {Y V U : ℕ → Type} [∀ n, Field (Y n)] [∀ n, Field (V n)] [∀ n, Field (U n)]
    [∀ n, Algebra K (Y n)] [∀ n, Algebra K (V n)] [∀ n, Algebra K (U n)]
    [∀ n, FiniteDimensional K (U n)]
    (resolution : ∀ n, Y n ≃ₐ[K] V n)
    (normalization : ∀ n, V n ≃ₐ[K] U n)
    {D : ℕ → Type} [∀ n, Fintype (D n)]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [∀ n, Algebra.IsSeparable K (U n)] (sheets : ∀ n, D n ≃ (U n →ₐ[K] Ω)) :
    (∀ n, Module.finrank K (Y n) = Fintype.card (D n)) ∧
    ∃ basis : ∀ n, Module.Basis (D n) K (U n),
      ∃ b : ∀ n, D n → Y n, (∀ n, LinearIndependent K (b n)) ∧
        ∀ n i, normalization n (resolution n (b n i)) = basis n i := by
  exact volume_sheet_indexed_basis (D := D) resolution normalization fun n =>
    (AlgHom.card K (U n) Ω).symm.trans (Fintype.card_congr (sheets n).symm)

#print axioms volume_generic_fibre_basis
end Q473Plus.Cad
