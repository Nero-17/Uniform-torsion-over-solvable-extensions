import Kummer473ClosedCycleBound110
import Kummer473CycleLabelSeparate114
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical

theorem closedCycleReturn114 {K : Type} [Field K] {C B : Scheme.{0}}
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
        (univ.filter fun z : S => ∃ m ∈ Finset.Ico 1 s, (loop ^ m) z = z).card := by
  refine closedCycleBound110 (K := K) f y fiber e s loop positive mark marked base ?_
    (cycleLabelSeparate114 (K := K) _ e loop base label invariant initial) ?_
  · intro x hx j m hm hlt h
    exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hm ((returns x hx j m).mp h))
  · intro x hx j
    exact (returns x hx j (e x)).mpr (dvd_refl _)

end Q473.Kummer473
