import Kummer473ResidueDegree83
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical
noncomputable section
variable (C : Scheme.{0})

def markedSheets106 (K : Type) [Field K] [∀ x : C, Algebra K (C.residueField x)]
    (points : Finset C) (e : C → ℕ) :=
  points.sigma (fun x => (univ : Finset (Fin (e x))) ×ˢ
    (univ : Finset (Fin (Module.finrank K (C.residueField x)))))

theorem markedSheetsCard106 (K : Type) [Field K] [∀ x : C, Algebra K (C.residueField x)]
    (points : Finset C) (e : C → ℕ) :
    (markedSheets106 C K points e).card =
      ∑ x ∈ points, e x * Module.finrank K (C.residueField x) := by
  unfold markedSheets106
  rw [Finset.card_sigma]
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin]

end
end Q473.Kummer473
