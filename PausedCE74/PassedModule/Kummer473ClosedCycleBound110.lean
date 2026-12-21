import Kummer473CycleEncodingInj110
import Kummer473OrbitSegmentFixed110
import Kummer473FixedSheetFiber106
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical

theorem closedCycleBound110 {K : Type} [Field K] {C B : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (f : C ⟶ B) (y : B)
    (fiber : Set.Finite {x : C | f x = y}) (e : C → ℕ) (s : ℕ)
    {S : Type} [Fintype S] (loop : Equiv.Perm S)
    (positive : ∀ x, f x = y → 0 < e x)
    (mark : Set C) (marked : ∀ x, x ∈ mark ↔ e x < s ∧ IsClosed ({x} : Set C) ∧
      FiniteDimensional K (C.residueField x))
    (base : ∀ x : C, Fin (Module.finrank K (C.residueField x)) → S)
    (minimal : ∀ x ∈ (fiber.toFinset.filter fun x => x ∈ mark), ∀ j, ∀ m : ℕ, 0 < m → m < e x →
      (loop ^ m) (base x j) ≠ base x j)
    (separate : ∀ x ∈ (fiber.toFinset.filter fun x => x ∈ mark), ∀ y ∈ (fiber.toFinset.filter fun x => x ∈ mark), ∀ j k, ∀ i : Fin (e x), ∀ l : Fin (e y),
      (loop ^ i.val) (base x j) = (loop ^ l.val) (base y k) →
      (⟨x,j⟩ : Σ z : C, Fin (Module.finrank K (C.residueField z))) = ⟨y,k⟩)
    (period : ∀ x ∈ (fiber.toFinset.filter fun x => x ∈ mark), ∀ j,
      (loop ^ e x) (base x j) = base x j) :
    (∑ x ∈ fiber.toFinset.filter (fun x => x ∈ mark),
      e x * Module.finrank K (C.residueField x)) ≤
        (univ.filter fun z : S => ∃ m ∈ Finset.Ico 1 s, (loop ^ m) z = z).card := by
  have hi := cycleEncodingInj110 (K := K)
    (fiber.toFinset.filter fun x => x ∈ mark) e loop base minimal separate
  rw [← markedSheetsCard106 C K, ← Finset.card_image_of_injOn hi]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨⟨x,i,j⟩,hx,rfl⟩ := Finset.mem_image.mp hz
  simp only [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hm : x ∈ (fiber.toFinset.filter fun x => x ∈ mark) := (Finset.mem_sigma.mp hx).1
  obtain ⟨hf, hp⟩ := Finset.mem_filter.mp hm
  have hxy : f x = y := by simpa using hf
  refine ⟨e x, Finset.mem_Ico.mpr ⟨positive x hxy, ((marked x).mp hp).1⟩, ?_⟩
  exact orbitSegmentFixed110 loop (base x j) (e x) i.val (period x hm j)

end Q473.Kummer473
