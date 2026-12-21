import Kummer473MarkedSheets106
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical

theorem fixedSheetFiber106 {K : Type} [Field K] {C B : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (f : C ⟶ B) (y : B)
    (fiber : Set.Finite {x : C | f x = y}) (mark : Set C) (e : C → ℕ)
    {S : Type} [Fintype S] (loop : Equiv.Perm S) (powers : Finset ℕ)
    (encode : (Σ x : C, Fin (e x) × Fin (Module.finrank K (C.residueField x))) → S)
    (inj : Set.InjOn encode ↑(markedSheets106 C K
      (fiber.toFinset.filter fun x => x ∈ mark) e))
    (fixed : ∀ a ∈ markedSheets106 C K (fiber.toFinset.filter fun x => x ∈ mark) e,
      ∃ m ∈ powers, (loop ^ m) (encode a) = encode a) :
    (∑ x ∈ fiber.toFinset.filter (fun x => x ∈ mark),
      e x * Module.finrank K (C.residueField x)) ≤
        (univ.filter fun z : S => ∃ m ∈ powers, (loop ^ m) z = z).card := by
  rw [← markedSheetsCard106 C K, ← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fixed a ha⟩

end Q473.Kummer473
