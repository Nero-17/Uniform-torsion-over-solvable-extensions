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
  refine markedFiberBound102 (K := K) f y fiber {x | e x < s} e ?_ deg
  intro x _ hx
  change e x < s at hx
  omega

end Q473.Kummer473
