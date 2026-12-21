import Kummer473MarkedFiberBound102
namespace Q473.Kummer473
open AlgebraicGeometry CategoryTheory Finset
open scoped Classical

theorem finiteInertiaFiber106 {K : Type} [Field K] {C B : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (f : C ⟶ B) (y : B)
    (fiber : Set.Finite {x : C | f x = y}) (e : C → ℕ)
    {s b : ℕ} (deg : ∀ x : C, f x = y → e x < s →
      Module.finrank K (C.residueField x) ≤ b) :
    (∑ x ∈ fiber.toFinset.filter (fun x => e x < s ∧ IsClosed ({x} : Set C) ∧
        FiniteDimensional K (C.residueField x)), e x * Module.finrank K (C.residueField x))
      ≤ fiber.toFinset.card * ((s-1)*b) := by
  have hr : ∀ x : C, f x = y → x ∈ {x | e x < s} → e x ≤ s-1 := by
    intro x _ hx
    change e x < s at hx
    omega
  simpa only [Set.mem_setOf_eq] using
    markedFiberBound102 (d := s-1) (K := K) f y fiber {x | e x < s} e hr deg

end Q473.Kummer473
