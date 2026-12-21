import Kummer473ClosedCycleFixedSum114
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical

theorem infiniteCycleFixedSum118 {K : Type} [Field K] {C B : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (f : C ⟶ B) (y : B)
    (fiber : Set.Finite {x : C | f x = y}) (e : C → ℕ) (ε v : ℝ) (hε : 0 < ε) (hv : 0 < v)
    {S : Type} [Fintype S] (loop : Equiv.Perm S)
    (positive : ∀ x, f x = y → 0 < e x)
    (mark : Set C) (marked : ∀ x, x ∈ mark ↔ ε * (e x : ℝ) * v < 1 ∧ IsClosed ({x} : Set C) ∧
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
        ∑ m ∈ Finset.Ico 1 ⌈1 / (ε*v)⌉₊, (univ.filter fun z : S => (loop ^ m) z = z).card := by
  have hm : ∀ x, x ∈ mark ↔ e x < ⌈1 / (ε*v)⌉₊ ∧ IsClosed ({x} : Set C) ∧
      FiniteDimensional K (C.residueField x) := fun x =>
    (marked x).trans (infiniteMarkSet114 (K := K) ε v hε hv e x)
  exact closedCycleFixedSum114 (K := K) f y fiber e ⌈1 / (ε*v)⌉₊ loop positive
    mark hm base label invariant initial returns

end Q473.Kummer473
