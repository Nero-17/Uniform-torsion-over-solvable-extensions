import Kummer473ClosedCycleReturn114
import Kummer473InfiniteMarkIco114
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical

theorem closedCycleFixedSum114 {K : Type} [Field K] {C B : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (f : C ⟶ B) (y : B)
    (fiber : Set.Finite {x : C | f x = y}) (e : C → ℕ) (s : ℕ)
    {S : Type} [Fintype S] (loop : Equiv.Perm S)
    (positive : ∀ x, f x = y → 0 < e x)
    (mark : Set C) (marked : ∀ x, x ∈ mark ↔ e x < s ∧ IsClosed ({x} : Set C) ∧
      FiniteDimensional K (C.residueField x))
    (base : ∀ x : C, Fin (Module.finrank K (C.residueField x)) → S)
    (label : S → Option (Σ x : C, Fin (Module.finrank K (C.residueField x))))
    (invariant : ∀ z, label (loop z) = label z)
    (initial : ∀ x ∈ (fiber.toFinset.filter fun x => x ∈ mark), ∀ j,
      label (base x j) = some ⟨x,j⟩)
    (returns : ∀ x ∈ (fiber.toFinset.filter fun x => x ∈ mark), ∀ j (m : ℕ),
      (loop ^ m) (base x j) = base x j ↔ e x ∣ m) :
    (∑ x ∈ fiber.toFinset.filter (fun x => x ∈ mark),
      e x * Module.finrank K (C.residueField x)) ≤
        ∑ m ∈ Finset.Ico 1 s, (univ.filter fun z : S => (loop ^ m) z = z).card := by
  have hb := closedCycleReturn114 (K := K) f y fiber e s loop positive mark marked
    base label invariant initial returns
  refine hb.trans ?_
  let fixed := fun m : ℕ => univ.filter fun z : S => (loop ^ m) z = z
  calc
    _ ≤ ((Finset.Ico 1 s).biUnion fixed).card := by
      apply Finset.card_le_card
      intro z hz
      simp only [Finset.mem_filter] at hz
      obtain ⟨_,m,hm,he⟩ := hz
      exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    _ ≤ _ := Finset.card_biUnion_le

end Q473.Kummer473
